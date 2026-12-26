module

public import PathLaws.Whittaker.Defs
import PathLaws.Whittaker.BoundaryFourierTail
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace PathLaws.Whittaker

noncomputable section

private theorem restrict_volume_orthant (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Ici 0) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ici 0)) := by
  rw [volume_pi, ← Set.pi_univ_Ici, Measure.restrict_pi_pi]
  rfl

private theorem regulated_orthant {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (hB : ∀ v, Integrable (boundaryFourierIntegrand B v)) (hc : Continuous B)
    (hBi : Integrable B) (T ε : ℝ) (hε : 0 < ε) :
    let f := fun d : Fin n → ℝ ↦ B d * Complex.exp (Complex.I * ↑(T * trace d)) *
      ∏ j, ((ε : ℂ) + Complex.I * d j)⁻¹
    let g := fun v : Fin n → ℝ ↦
      Complex.exp (↑(-ε * trace (v + fun _ ↦ T)) : ℂ) * boundaryFourier B hB v
    Integrable f ∧ IntegrableOn g {v | ∀ j, -T ≤ v j} ∧
      (∫ d, f d) = ∫ v in {v | ∀ j, -T ≤ v j}, g v := by
  classical
  let c : Fin n → ℝ := fun _ ↦ T
  let μ : Measure (Fin n → ℝ) := volume.restrict (Ici 0)
  let H : (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun p ↦
    Complex.exp (↑(-ε * trace p.2) : ℂ) * boundaryFourierIntegrand B (p.2 - c) p.1
  let z : ℝ → ℂ := fun d ↦ (ε : ℂ) + Complex.I * d
  -- Astra (6). Each one-dimensional integral is the positive-regulator Cauchy factor.
  have hz (d : ℝ) : (-z d).re < 0 := by
    simpa [z, Complex.mul_re] using neg_lt_zero.mpr hε
  have hscalar (d : ℝ) : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z d * u)) (Ici 0) ∧
      (∫ u : ℝ in Ici 0, Complex.exp (-z d * u)) = (z d)⁻¹ := by
    refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_complex_Ioi (hz d) 0), ?_⟩
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi (hz d)]
    simp [div_eq_mul_inv]
  -- The norm of the joint integrand is a product of an L¹ amplitude and a real Laplace weight.
  have hweight : Integrable (fun u : Fin n → ℝ ↦ Real.exp (-ε * trace u)) μ := by
    change Integrable _ (volume.restrict (Ici 0))
    rw [restrict_volume_orthant]
    simp only [trace, Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod fun _ : Fin n ↦
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0)
  have hH : Integrable H (volume.prod μ) := by
    refine (hBi.norm.mul_prod hweight).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · dsimp only [H, boundaryFourierIntegrand, trace, c]
      fun_prop
    · exact Eventually.of_forall fun p ↦ by
        simp [H, boundaryFourierIntegrand, Complex.norm_exp,
          Complex.mul_re, mul_comm]
  -- Evaluate the Laplace coordinates first to recover the original regularized integral.
  have hfirst (d : Fin n → ℝ) : (∫ u, H (d, u) ∂μ) =
      B d * Complex.exp (Complex.I * ↑(T * trace d)) * ∏ j, (z (d j))⁻¹ := by
    have hphase (u : Fin n → ℝ) : H (d, u) =
        (B d * Complex.exp (Complex.I * ↑(T * trace d))) *
          ∏ j, Complex.exp (-z (d j) * (u j : ℂ)) := by
      have hsum : (↑(-ε * trace u) : ℂ) + -Complex.I * ↑(∑ j, (u - c) j * d j) =
          Complex.I * ↑(T * trace d) + ∑ j, -z (d j) * (u j : ℂ) := by
        simp only [trace, Pi.sub_apply, c, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_sub,
          z, neg_add, add_mul, Finset.sum_add_distrib, neg_mul]
        simp only [mul_assoc, mul_comm (↑(d _) : ℂ), Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      simp only [H, boundaryFourierIntegrand, ← Complex.exp_sum]
      calc
        _ = B d * Complex.exp ((↑(-ε * trace u) : ℂ) +
            -Complex.I * ↑(∑ j, (u - c) j * d j)) := by rw [Complex.exp_add]; ring
        _ = _ := by rw [hsum, Complex.exp_add, mul_assoc]
    simp_rw [hphase, integral_const_mul]
    rw [show μ = Measure.pi (fun _ : Fin n ↦ volume.restrict (Ici (0 : ℝ))) from
      restrict_volume_orthant n,
      integral_fintype_prod_eq_prod (fun (j : Fin n) (u : ℝ) ↦ Complex.exp (-z (d j) * u))]
    simp_rw [(hscalar _).2]
  -- Evaluating in the opposite order produces the Fourier transform at the translated frequency.
  have hsecond (u : Fin n → ℝ) : (∫ d, H (d, u)) =
      Complex.exp (↑(-ε * trace u) : ℂ) * boundaryFourier B hB (u - c) := by
    simp only [H, boundaryFourier, integral_const_mul]
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.addRight (-c)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume (-c)
  have hpre : e ⁻¹' {v | ∀ j, -T ≤ v j} = Ici 0 := by
    ext u
    change (∀ j, -T ≤ u j + -T) ↔ ∀ j, 0 ≤ u j
    simp
  have hg (u : Fin n → ℝ) :
      Complex.exp (↑(-ε * trace (e u + c)) : ℂ) * boundaryFourier B hB (e u) =
        ∫ d, H (d, u) := by
    rw [hsecond]
    change Complex.exp (↑(-ε * trace (u + -c + c)) : ℂ) * boundaryFourier B hB (u + -c) = _
    rw [sub_eq_add_neg, neg_add_cancel_right]
  -- Translate Lebesgue measure to the lower orthant with corner at -T.
  dsimp only
  refine ⟨hH.integral_prod_left.congr (Eventually.of_forall hfirst), ?_, ?_⟩
  · have hrestricted := he.restrict_preimage_emb e.measurableEmbedding {v | ∀ j, -T ≤ v j}
    rw [hpre] at hrestricted
    exact (hrestricted.integrable_comp_emb e.measurableEmbedding).mp
      (hH.integral_prod_right.congr (Eventually.of_forall fun u ↦ (hg u).symm))
  · calc
      _ = ∫ d, ∫ u, H (d, u) ∂μ := integral_congr_ae (Eventually.of_forall fun d ↦ (hfirst d).symm)
      _ = ∫ u, (∫ d, H (d, u)) ∂μ := integral_integral_swap (f := fun d u ↦ H (d, u)) hH
      _ = ∫ u in e ⁻¹' {v | ∀ j, -T ≤ v j},
          Complex.exp (↑(-ε * trace (e u + c)) : ℂ) * boundaryFourier B hB (e u) := by
        rw [hpre]
        exact integral_congr_ae (μ := μ) (Eventually.of_forall fun u ↦ (hg u).symm)
      _ = _ := he.setIntegral_preimage_emb e.measurableEmbedding
        (fun v ↦ Complex.exp (↑(-ε * trace (v + c)) : ℂ) * boundaryFourier B hB v)
        {v | ∀ j, -T ≤ v j}

private theorem boundary_fourier_integrable {n : ℕ} {B : (Fin n → ℝ) → ℂ}
    (hc : HasCompactSupport B) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    ∃ hB : ∀ v, Integrable (boundaryFourierIntegrand B v), Integrable (boundaryFourier B hB) := by
  -- Apply the uniform Fourier bound to the singleton family at order n + 1.
  have hderiv (k : ℕ) : ∃ C : ℝ, ∀ (_ : Unit) d, ‖iteratedFDeriv ℝ k B d‖ ≤ C := by
    have hcompact : HasCompactSupport (iteratedFDeriv ℝ k B) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset k)
    obtain ⟨C, hC⟩ :=
      (hs.continuous_iteratedFDeriv (m := k) (by simp)).norm.bddAbove_range_of_hasCompactSupport
        hcompact.norm
    exact ⟨C, fun _ d ↦ hC (mem_range_self d)⟩
  obtain ⟨hi, htail⟩ := boundary_fourier_uniform_tail n (tsupport B) hc
    (fun _ : Unit ↦ B) (fun _ ↦ hs) (fun _ ↦ Subset.rfl) hderiv
  obtain ⟨C, hC, hbound⟩ := htail (n + 1)
  have hweight : Integrable (fun v : Fin n → ℝ ↦ (1 + ‖v‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
    apply integrable_one_add_norm
    rw [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have hmeas : StronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      boundaryFourierIntegrand B p.1 p.2) := by
    apply Continuous.stronglyMeasurable
    unfold boundaryFourierIntegrand
    fun_prop
  refine ⟨hi (), (hweight.const_mul C).mono' hmeas.integral_prod_right'.aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun v ↦ by
    simpa only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖v‖), Real.rpow_natCast,
      zpow_neg, zpow_natCast] using hbound () v

private theorem integral_boundary_fourier {n : ℕ} {B : (Fin n → ℝ) → ℂ}
    (hc : Continuous B) (hBi : Integrable B)
    (hB : ∀ v, Integrable (boundaryFourierIntegrand B v))
    (hF : Integrable (boundaryFourier B hB)) :
    (∫ v, boundaryFourier B hB v) = (((2 * Real.pi : ℝ) : ℂ)^n * B 0) := by
  -- The Euclidean-space chart preserves volume and gives Mathlib's normalized Fourier phase.
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let G : EuclideanSpace ℝ (Fin n) → ℂ := B ∘ e.symm
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have he : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_ofLp _
  have hG : Integrable G := he.integrable_comp_of_integrable hBi
  have hGc : Continuous G := hc.comp (PiLp.continuous_ofLp 2 _)
  have hnormalize (w : EuclideanSpace ℝ (Fin n)) :
      𝓕 G w = boundaryFourier B hB (a • e.symm w) := by
    rw [Real.fourier_eq', boundaryFourier,
      ← he.integral_comp e.symm.measurableEmbedding (boundaryFourierIntegrand B (a • e.symm w))]
    refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_)
    simp only [boundaryFourierIntegrand, G, Function.comp_apply, smul_eq_mul, mul_comm (B _)]
    refine congrArg (fun ζ : ℂ ↦ Complex.exp ζ * B (e.symm d)) ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e, MeasurableEquiv.coe_toLp_symm,
      Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, a]
    push_cast
    ring
  have hFG : Integrable (𝓕 G) := by
    rw [funext hnormalize]
    exact he.integrable_comp_of_integrable (hF.comp_smul ha.ne')
  -- Fourier inversion at zero and the dilation by 2π give the requested normalization.
  have hinv := hG.fourierInv_fourier_eq hFG (v := 0) hGc.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  have hinner (w : EuclideanSpace ℝ (Fin n)) : inner ℝ w 0 = 0 := by simp
  simp only [hinner, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hinv
  have hscale : (∫ w, 𝓕 G w) = (a ^ n)⁻¹ • ∫ v, boundaryFourier B hB v := by
    simp_rw [hnormalize]
    rw [he.integral_comp e.symm.measurableEmbedding (fun v ↦ boundaryFourier B hB (a • v)),
      Measure.integral_comp_smul_of_nonneg volume _ a (hR := ha.le),
      Module.finrank_pi, Fintype.card_fin]
  have hzero : G 0 = B 0 := rfl
  rw [hscale, hzero] at hinv
  calc
    _ = (a ^ n) • ((a ^ n)⁻¹ • ∫ v, boundaryFourier B hB v) := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]
    _ = _ := by rw [hinv, Complex.real_smul, Complex.ofReal_pow]

/-- Orthant boundary formula (17) and its expanding-orthant limit in Astra §7. -/
theorem cauchy_full_boundary (n : ℕ) (B : (Fin n → ℝ) → ℂ)
    (hc : HasCompactSupport B) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    ∃ hB : ∀ v, Integrable (boundaryFourierIntegrand B v),
      let F := boundaryFourier B hB
      Integrable F ∧
      (∀ T : ℝ,
        let f := fun (ε : ℝ) (d : Fin n → ℝ) => B d * Complex.exp (Complex.I * ↑(T * trace d)) *
          ∏ j, ((ε : ℂ) + Complex.I * d j)⁻¹
        (∀ ε > 0, Integrable (f ε)) ∧
        Tendsto (fun ε => ∫ d, f ε d) (𝓝[>] 0)
          (𝓝 (∫ v in {v | ∀ j, -T ≤ v j}, F v))) ∧
      Tendsto (fun T : ℝ => ∫ v in {v | ∀ j, -T ≤ v j}, F v) atTop
        (𝓝 (((2 * Real.pi : ℝ) : ℂ)^n * B 0)) := by
  obtain ⟨hB, hF⟩ := boundary_fourier_integrable hc hs
  have hBi : Integrable B := hs.continuous.integrable_of_hasCompactSupport hc
  refine ⟨hB, hF, ?_, ?_⟩
  · intro T
    let S : Set (Fin n → ℝ) := {v | ∀ j, -T ≤ v j}
    let g := fun (ε : ℝ) (v : Fin n → ℝ) ↦
      Complex.exp (↑(-ε * trace (v + fun _ ↦ T)) : ℂ) * boundaryFourier B hB v
    have hreg ε (hε : 0 < ε) := regulated_orthant B hB hs.continuous hBi T ε hε
    refine ⟨fun ε hε ↦ (hreg ε hε).1, ?_⟩
    -- On the shifted orthant the damping is bounded by one and converges pointwise to one.
    have hlimit : Tendsto (fun ε ↦ ∫ v in S, g ε v) (𝓝[>] 0)
        (𝓝 (∫ v in S, boundaryFourier B hB v)) := by
      have hS : MeasurableSet S := (isClosed_Ici (a := fun _ : Fin n ↦ -T)).measurableSet
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖boundaryFourier B hB v‖)
        ?_ ?_ hF.norm.integrableOn ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hreg ε hε).2.1.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine (ae_restrict_mem hS).mono fun v hv ↦ ?_
        have htrace : 0 ≤ trace (v + fun _ ↦ T) := Finset.sum_nonneg fun j _ ↦ by
          change 0 ≤ v j + T
          exact neg_le_iff_add_nonneg.mp (hv j)
        have hdamp : Real.exp (-ε * trace (v + fun _ : Fin n ↦ T)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) htrace)
        rw [norm_mul, Complex.norm_exp_ofReal]
        exact mul_le_of_le_one_left (norm_nonneg _) hdamp
      · exact Eventually.of_forall fun v ↦ by
          have hg : Continuous (fun ε ↦ g ε v) := by dsimp only [g]; fun_prop
          have hzero : g 0 v = boundaryFourier B hB v := by simp [g]
          exact hzero ▸ (hg.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    refine hlimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hreg ε hε).2.2.symm
  · -- The orthants exhaust the full space as T increases.
    let S : ℝ → Set (Fin n → ℝ) := fun T ↦ Ici (fun _ ↦ -T)
    have hS : Monotone S := fun _ _ h _ hv j ↦ (neg_le_neg h).trans (hv j)
    have hunion : ⋃ T, S T = univ := by
      refine eq_univ_of_forall fun v ↦ ?_
      refine mem_iUnion.mpr ⟨‖v‖, fun j ↦ ?_⟩
      exact (neg_le_neg (norm_le_pi_norm v j)).trans (by
        rw [Real.norm_eq_abs]; exact neg_abs_le (v j))
    have hlimit := tendsto_setIntegral_of_monotone (fun T ↦ (isClosed_Ici (a := fun _ : Fin n ↦ -T)).measurableSet)
      hS (hF.integrableOn (s := ⋃ T, S T))
    rw [hunion, setIntegral_univ, integral_boundary_fourier hs.continuous hBi hB hF] at hlimit
    exact hlimit

end

end PathLaws.Whittaker
