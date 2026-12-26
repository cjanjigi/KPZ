module

public import PathLaws.Whittaker.BoundaryFourierTail
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace PathLaws.Whittaker

noncomputable section

private def positiveOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  univ.pi (fun _ => Ioi 0)

private theorem measurableSet_positiveOrthant (m : ℕ) :
    MeasurableSet (positiveOrthant m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

private theorem volume_positiveOrthant (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).restrict (positiveOrthant m) =
      Measure.pi (fun _ => volume.restrict (Ioi 0)) :=
  Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure ℝ)) (fun _ => Ioi 0)

private def traceLaplaceFactor (ε x t : ℝ) : ℂ :=
  Complex.exp (-((ε : ℂ) + Complex.I * (x : ℂ)) * (t : ℂ))

-- The modulus only depends on the positive regulator and the Laplace coordinate.
private theorem norm_traceLaplaceFactor (ε x t : ℝ) :
    ‖traceLaplaceFactor ε x t‖ = Real.exp (-ε * t) := by
  simp [traceLaplaceFactor, Complex.norm_exp, Complex.mul_re]

private theorem integral_traceLaplaceFactor {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (traceLaplaceFactor ε x) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), traceLaplaceFactor ε x t) =
        ((ε : ℂ) + Complex.I * (x : ℂ))⁻¹ := by
  have hneg : (-((ε : ℂ) + Complex.I * (x : ℂ))).re < 0 := by
    simpa [Complex.mul_re] using hε
  refine ⟨integrableOn_exp_mul_complex_Ioi hneg 0, ?_⟩
  simp only [traceLaplaceFactor, integral_exp_mul_complex_Ioi hneg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div]

private theorem traceLaplace_phase {n : ℕ} (ε : ℝ) (d : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    (∏ j, traceLaplaceFactor ε (Fin.snoc (α := fun _ => ℝ) d (-trace d) j) (v j)) =
      Complex.exp ((-ε * trace v : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ↑(∑ j : Fin n, (v j.castSucc - v (Fin.last n)) * d j)) := by
  -- The last component of the trace-zero row subtracts the same frequency in every coordinate.
  have hdot : (∑ j, Fin.snoc (α := fun _ => ℝ) d (-trace d) j * v j) =
      ∑ j : Fin n, (v j.castSucc - v (Fin.last n)) * d j := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ j : Fin n, d j * v j.castSucc) = ∑ j : Fin n, v j.castSucc * d j by
      simp only [mul_comm]]
    unfold trace
    ring
  have hdotC : (∑ j, (↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j) : ℂ) * ↑(v j)) =
      ↑(∑ j : Fin n, (v j.castSucc - v (Fin.last n)) * d j) := by
    exact_mod_cast hdot
  simp only [traceLaplaceFactor, ← Complex.exp_sum, ← Complex.exp_add,
    neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, ← Complex.ofReal_sum, hdotC, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  unfold trace
  ring

-- Use the fixed orthant in Astra (6), with absolute integrability before exchanging integrals.
private theorem traceCauchy_laplace {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (hB : Continuous B) (hI : Integrable B)
    (hF : ∀ v, Integrable (boundaryFourierIntegrand B v)) {ε : ℝ} (hε : 0 < ε) :
    let g := fun v : Fin (n + 1) → ℝ =>
      Complex.exp ((-ε * trace v : ℝ) : ℂ) *
        boundaryFourier B hF (fun j => v j.castSucc - v (Fin.last n))
    let f := fun d : Fin n → ℝ =>
      let full : Fin (n + 1) → ℝ := Fin.snoc d (-trace d)
      B d * ∏ j, ((ε : ℂ) + Complex.I * (full j : ℂ))⁻¹
    Integrable f ∧ IntegrableOn g (positiveOrthant (n + 1)) ∧
      (∫ d, f d) = ∫ v in positiveOrthant (n + 1), g v := by
  let μ : Measure (Fin (n + 1) → ℝ) := volume.restrict (positiveOrthant (n + 1))
  let L := fun (d : Fin n → ℝ) (v : Fin (n + 1) → ℝ) =>
    ∏ j, traceLaplaceFactor ε (Fin.snoc (α := fun _ => ℝ) d (-trace d) j) (v j)
  let F := fun p : (Fin n → ℝ) × (Fin (n + 1) → ℝ) => B p.1 * L p.1 p.2
  have hdom : Integrable (fun v : Fin (n + 1) → ℝ => ∏ j, Real.exp (-ε * v j)) μ := by
    rw [show μ = _ from volume_positiveOrthant (n + 1)]
    exact Integrable.fintype_prod (fun _ => integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0)
  have hmeas : Continuous F := by
    have ht : Continuous (fun d : Fin n → ℝ => trace d) := by
      unfold trace
      fun_prop
    have hf (j : Fin (n + 1)) : Continuous (fun d : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) d (-trace d) j) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact continuous_neg.comp ht
      · simpa only [Fin.snoc_castSucc] using continuous_apply i
    exact (hB.comp continuous_fst).mul (continuous_finsetProd _ fun j _ =>
      Complex.continuous_exp.comp ((continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp ((hf j).comp continuous_fst)))).neg.mul
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))))
  -- The product of scalar exponential moduli times ‖B‖ is an integrable majorant.
  have hFI : Integrable F (volume.prod μ) :=
    ((hI.norm).mul_prod hdom).mono' hmeas.aestronglyMeasurable <|
      ae_of_all _ fun p => by
        simp only [F, L, norm_mul, norm_prod, norm_traceLaplaceFactor, le_refl]
  have hprod (d : Fin n → ℝ) :
      (∫ v, L d v ∂μ) =
        ∏ j, ((ε : ℂ) + Complex.I * (Fin.snoc (α := fun _ => ℝ) d (-trace d) j : ℂ))⁻¹ := by
    simp only [L, μ, volume_positiveOrthant, integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun j _ => (integral_traceLaplaceFactor hε _).2
  have hFourier (v : Fin (n + 1) → ℝ) :
      (∫ d, F (d, v)) = Complex.exp ((-ε * trace v : ℝ) : ℂ) *
        boundaryFourier B hF (fun j => v j.castSucc - v (Fin.last n)) := by
    simp only [F, L, traceLaplace_phase, boundaryFourier, boundaryFourierIntegrand]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  have hCauchy (d : Fin n → ℝ) :
      (∫ v, F (d, v) ∂μ) =
        B d * ∏ j, ((ε : ℂ) + Complex.I * (Fin.snoc (α := fun _ => ℝ) d (-trace d) j : ℂ))⁻¹ := by
    change (∫ v, B d * L d v ∂μ) = _
    rw [integral_const_mul, hprod]
  refine ⟨hFI.integral_prod_left.congr (ae_of_all _ hCauchy),
    hFI.integral_prod_right.congr (ae_of_all _ hFourier), ?_⟩
  calc
    _ = ∫ d, ∫ v, F (d, v) ∂μ := integral_congr_ae (ae_of_all _ fun d => (hCauchy d).symm)
    _ = ∫ p, F p ∂volume.prod μ := (integral_prod F hFI).symm
    _ = _ := by rw [integral_prod_symm F hFI]; exact integral_congr_ae (ae_of_all _ hFourier)

private def traceShear (n : ℕ) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun p := (p.1, fun j => p.2 j + p.1)
  invFun p := (p.1, fun j => p.2 j - p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1, fun j => p.2 j + p.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1, fun j => p.2 j - p.1))
    fun_prop

private theorem measurePreserving_traceShear (n : ℕ) : MeasurePreserving (traceShear n) := by
  change MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => (p.1, fun j => p.2 j + p.1))
    (volume.prod volume) (volume.prod volume)
  refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (t : ℝ) (u : Fin n → ℝ) j => u j + t)
    ?_ (ae_of_all _ fun t => map_add_right_eq_self volume (fun _ : Fin n => t))
  change Measurable (fun p : ℝ × (Fin n → ℝ) => fun j => p.2 j + p.1)
  fun_prop

private def traceLaplaceChart (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (traceShear n).trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm

private theorem measurePreserving_traceLaplaceChart (n : ℕ) :
    MeasurePreserving (traceLaplaceChart n) :=
  ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm).comp
    (measurePreserving_traceShear n)

private theorem traceLaplaceChart_apply {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    traceLaplaceChart n (t, u) = Fin.snoc (fun j => u j + t) t := by
  change Fin.insertNth (α := fun _ => ℝ) (Fin.last n) t (fun j => u j + t) = _
  exact Fin.insertNth_last' t _

private def traceLowerBound {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Fin.snoc (-u) 0)

private theorem traceLowerBound_lt {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    traceLowerBound u < t ↔ 0 < t ∧ ∀ j, 0 < u j + t := by
  simp only [traceLowerBound, Finset.sup'_lt_iff, Finset.mem_univ, true_implies,
    Fin.forall_iff_succAbove (Fin.last n), Fin.succAbove_last, Fin.snoc_last,
    Fin.snoc_castSucc, Pi.neg_apply, neg_lt_iff_pos_add, add_comm t]

private theorem traceLaplaceChart_mem {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    traceLaplaceChart n (t, u) ∈ positiveOrthant (n + 1) ↔ t ∈ Ioi (traceLowerBound u) := by
  rw [mem_Ioi, traceLowerBound_lt, traceLaplaceChart_apply]
  simp only [positiveOrthant, mem_univ_pi, mem_Ioi, Fin.forall_iff_succAbove (Fin.last n),
    Fin.succAbove_last, Fin.snoc_last, Fin.snoc_castSucc]

private theorem trace_traceLaplaceChart {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    trace (traceLaplaceChart n (t, u)) = trace u + (n + 1 : ℝ) * t := by
  simp only [traceLaplaceChart_apply, trace, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private def traceDamping {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  trace u + (n + 1 : ℝ) * traceLowerBound u

private theorem traceDamping_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ traceDamping u := by
  have h0 : 0 ≤ traceLowerBound u := by
    simpa only [traceLowerBound, Fin.snoc_last] using
      (Finset.le_sup' (Fin.snoc (-u) 0) (Finset.mem_univ (Fin.last n)))
  have hj (j : Fin n) : 0 ≤ u j + traceLowerBound u := by
    have hj := Finset.le_sup' (Fin.snoc (-u) 0) (Finset.mem_univ j.castSucc)
    simp only [Fin.snoc_castSucc, Pi.neg_apply] at hj
    exact neg_le_iff_add_nonneg'.mp (show -u j ≤ traceLowerBound u from hj)
  have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hj j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  unfold traceDamping trace
  linarith only [h0, hsum]

-- Change from orthant coordinates to (v_last, v_j - v_last) and integrate v_last.
private theorem traceCauchy_laplace_reduce {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (hB : Continuous B) (hI : Integrable B)
    (hF : ∀ v, Integrable (boundaryFourierIntegrand B v)) {ε : ℝ} (hε : 0 < ε) :
    let f := fun d : Fin n → ℝ =>
      let full : Fin (n + 1) → ℝ := Fin.snoc d (-trace d)
      B d * ∏ j, ((ε : ℂ) + Complex.I * (full j : ℂ))⁻¹
    let W := fun u => Complex.exp ((-ε * traceDamping u : ℝ) : ℂ) * boundaryFourier B hF u
    Integrable f ∧ Integrable W ∧
      (∫ d, f d) = (∫ u, W u) / (((n + 1 : ℝ) * ε : ℝ) : ℂ) := by
  let g := fun v : Fin (n + 1) → ℝ =>
    Complex.exp ((-ε * trace v : ℝ) : ℂ) *
      boundaryFourier B hF (fun j => v j.castSucc - v (Fin.last n))
  let G := (positiveOrthant (n + 1)).indicator g
  let H := fun p : ℝ × (Fin n → ℝ) => G (traceLaplaceChart n p)
  let c : ℂ := ↑((n + 1 : ℝ) * ε)
  obtain ⟨hCauchy, hg, heq⟩ := traceCauchy_laplace B hB hI hF hε
  -- The orthant restriction becomes an indicator on the ambient product measure.
  have hG : Integrable G := hg.integrable_indicator (measurableSet_positiveOrthant _)
  have hH : Integrable H (volume.prod volume) :=
    (measurePreserving_traceLaplaceChart n).integrable_comp_of_integrable hG
  have hneg : (-c).re < 0 := by
    dsimp [c]
    exact neg_neg_of_pos (by positivity)
  have hc : c ≠ 0 := by
    intro hc
    simp [hc] at hneg
  -- Each fiber is the half-line above the maximum of zero and the negative coordinates.
  have hinner (u : Fin n → ℝ) :
      (∫ t, H (t, u)) =
        (Complex.exp ((-ε * traceDamping u : ℝ) : ℂ) * boundaryFourier B hF u) / c := by
    have hHfun : (fun t => H (t, u)) = (Ioi (traceLowerBound u)).indicator
        (fun t => (boundaryFourier B hF u * Complex.exp ((-ε * trace u : ℝ) : ℂ)) *
          Complex.exp (-c * (t : ℂ))) := by
      funext t
      have he : Complex.exp ((-ε * trace (traceLaplaceChart n (t, u)) : ℝ) : ℂ) =
          Complex.exp ((-ε * trace u : ℝ) : ℂ) * Complex.exp (-c * (t : ℂ)) := by
        rw [trace_traceLaplaceChart, ← Complex.exp_add]
        congr 1
        push_cast [c]
        ring
      by_cases ht : t ∈ Ioi (traceLowerBound u)
      · simp only [H, G, indicator_of_mem ((traceLaplaceChart_mem t u).2 ht),
          indicator_of_mem ht, g, he]
        simp only [traceLaplaceChart_apply, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_right]
        ring
      · simp only [H, G, indicator_of_notMem (mt (traceLaplaceChart_mem t u).1 ht),
          indicator_of_notMem ht]
    rw [hHfun, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_complex_Ioi hneg]
    have he : Complex.exp ((-ε * traceDamping u : ℝ) : ℂ) =
        Complex.exp ((-ε * trace u : ℝ) : ℂ) *
          Complex.exp (-c * (traceLowerBound u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast [traceDamping, c]
      ring
    rw [he]
    ring
  have hquot := hH.integral_prod_right.congr (ae_of_all _ hinner)
  refine ⟨hCauchy, (hquot.mul_const c).congr (ae_of_all _ fun _ => div_mul_cancel₀ _ hc), ?_⟩
  calc
    _ = ∫ v, G v := heq.trans (integral_indicator (measurableSet_positiveOrthant _)).symm
    _ = ∫ p, H p ∂volume.prod volume :=
      ((measurePreserving_traceLaplaceChart n).integral_comp' G).symm
    _ = _ := by
      rw [integral_prod_symm H hH, ← integral_div]
      exact integral_congr_ae (ae_of_all _ hinner)

private theorem integrable_boundaryFourier_of_smooth_compact {n : ℕ}
    (B : (Fin n → ℝ) → ℂ) (hc : HasCompactSupport B) (hs : ContDiff ℝ ∞ B) :
    ∃ hF : ∀ v, Integrable (boundaryFourierIntegrand B v), Integrable (boundaryFourier B hF) := by
  have hderiv (k : ℕ) : ∃ C : ℝ, ∀ d, ‖iteratedFDeriv ℝ k B d‖ ≤ C := by
    have hcont := (hs.continuous_iteratedFDeriv (m := k) (by simp)).norm
    obtain ⟨C, hC⟩ := hc.bddAbove_image hcont.continuousOn
    refine ⟨max C 0, fun d => ?_⟩
    by_cases hd : d ∈ tsupport B
    · exact (hC (mem_image_of_mem _ hd)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h => hd (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k h)), norm_zero]
      exact le_max_right _ _
  -- Use a singleton family in the accepted Fourier-tail estimate.
  obtain ⟨hF, htail⟩ := boundary_fourier_uniform_tail n (tsupport B) hc
    (fun _ : Unit => B) (fun _ => hs) (fun _ => Subset.rfl)
    (fun k => let ⟨C, hC⟩ := hderiv k; ⟨C, fun _ => hC⟩)
  obtain ⟨C, _, hC⟩ := htail (n + 1)
  refine ⟨hF (), ?_⟩
  have hpow : Integrable (fun v : Fin n → ℝ => (1 + ‖v‖) ^ (-(↑(n + 1) : ℝ))) :=
    integrable_one_add_norm (by simp)
  apply (hpow.const_mul C).mono'
  · have hB := hs.continuous
    have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        boundaryFourierIntegrand B p.1 p.2) := by
      unfold boundaryFourierIntegrand
      fun_prop
    exact (hcont.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  · refine ae_of_all _ fun v => ?_
    have he : (1 + ‖v‖) ^ (-(↑(n + 1) : ℝ)) = (1 + ‖v‖) ^ (-(↑(n + 1) : ℤ)) := by
      exact_mod_cast Real.rpow_intCast (1 + ‖v‖) (-(↑(n + 1) : ℤ))
    exact he.symm ▸ hC () v

open scoped FourierTransform RealInnerProductSpace in
private theorem integral_boundaryFourier_eq {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (hB : Continuous B) (hI : Integrable B)
    (hF : ∀ v, Integrable (boundaryFourierIntegrand B v))
    (hFI : Integrable (boundaryFourier B hF)) :
    (∫ u, boundaryFourier B hF u) = (((2 * Real.pi : ℝ) : ℂ)^n * B 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : E → ℂ := B ∘ WithLp.ofLp
  let c : ℝ := 2 * Real.pi
  let T := boundaryFourier B hF
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : Integrable A := (PiLp.volume_preserving_ofLp _).integrable_comp_of_integrable hI
  -- Transport the normalized Euclidean Fourier transform to the free coordinates.
  have hphase (w : E) : 𝓕 A w = T (c • WithLp.ofLp w) := by
    rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    change Complex.exp (↑(-2 * Real.pi * ⟪WithLp.toLp 2 d, w⟫) * Complex.I) * B d =
      B d * Complex.exp (-Complex.I * ↑(∑ j, (c • WithLp.ofLp w) j * d j))
    rw [mul_comm (B d)]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Complex.ofReal_mul,
      Complex.ofReal_neg, c]
    ring
  have hTA : Integrable (𝓕 A) := by
    rw [funext hphase]
    exact (PiLp.volume_preserving_ofLp _).integrable_comp_of_integrable
      ((integrable_comp_smul_iff volume T hc.ne').2 hFI)
  have hAcont : Continuous A := hB.comp (PiLp.continuous_ofLp 2 _)
  have hInv := hA.fourierInv_fourier_eq hTA (v := 0) hAcont.continuousAt
  rw [Real.fourierInv_eq', show A 0 = B 0 from rfl] at hInv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, hphase] at hInv
  -- The frequency rescaling gives the Jacobian c⁻ⁿ in the inversion identity.
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))] at hInv
  change (∫ u, T (c • u)) = B 0 at hInv
  rw [Measure.integral_comp_smul_of_nonneg volume T c (hR := hc.le), Module.finrank_pi,
    Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow] at hInv
  have hcn : (c : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne')
  exact (inv_mul_eq_iff_eq_mul₀ hcn).mp hInv

/-- The equal-trace boundary limit and its Gamma normalization, Astra (18). -/
theorem cauchy_equal_trace_boundary (n : ℕ) (B : (Fin n → ℝ) → ℂ)
    (hc : HasCompactSupport B) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    let f := fun (ε : ℝ) (d : Fin n → ℝ) =>
      let full : Fin (n + 1) → ℝ := Fin.snoc d (-trace d)
      B d * ∏ j, ((ε : ℂ) + Complex.I * (full j : ℂ))⁻¹
    (∀ ε > 0, Integrable (f ε)) ∧
    Tendsto (fun ε : ℝ => (∫ d, f ε d) / Complex.Gamma ((n + 1 : ℝ) * ε : ℝ))
      (𝓝[>] 0) (𝓝 (((2 * Real.pi : ℝ) : ℂ)^n * B 0)) := by
  dsimp only
  have hI : Integrable B := hs.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hF, hFI⟩ := integrable_boundaryFourier_of_smooth_compact B hc hs
  refine ⟨fun ε hε => (traceCauchy_laplace B hs.continuous hI hF hε).1, ?_⟩
  let T := boundaryFourier B hF
  let W := fun (ε : ℝ) (u : Fin n → ℝ) => Complex.exp ((-ε * traceDamping u : ℝ) : ℂ) * T u
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  -- The damping factors lie in [0, 1] and converge pointwise to one.
  have hlim : Tendsto (fun ε => ∫ u, W ε u) (𝓝[>] 0) (𝓝 (∫ u, T u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖T u‖)
    · filter_upwards [hεpos] with ε hε
      exact (traceCauchy_laplace_reduce B hs.continuous hI hF hε).2.1.aestronglyMeasurable
    · filter_upwards [hεpos] with ε hε
      refine ae_of_all _ fun u => ?_
      simp only [W, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hε.le (traceDamping_nonneg u)]))
    · exact hFI.norm
    · refine ae_of_all _ fun u => ?_
      have hcont : Continuous (fun ε : ℝ => W ε u) := by unfold W; fun_prop
      simpa [W] using (hcont.continuousAt (x := 0)).continuousWithinAt.tendsto
        (s := Ioi (0 : ℝ))
  -- Gamma recurrence gives m ε Γ(m ε) = Γ(1 + m ε), which tends to one.
  let z := fun ε : ℝ => (((n + 1 : ℝ) * ε : ℝ) : ℂ)
  have hzcont : Continuous z := by unfold z; fun_prop
  have hz0 : z 0 = 0 := by simp [z]
  have hz : Tendsto (fun ε => z ε + 1) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
      hzcont.continuousAt.continuousWithinAt.tendsto
    simpa only [hz0, zero_add] using h.add_const 1
  have hGamma : Tendsto (fun ε => z ε * Complex.Gamma (z ε)) (𝓝[>] 0) (𝓝 1) := by
    have h := Complex.continuousAt_Gamma_one.tendsto.comp hz
    rw [Complex.Gamma_one] at h
    apply h.congr'
    filter_upwards [hεpos] with ε hε
    exact Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr (by positivity))
  have hnormalize := hlim.div hGamma one_ne_zero
  rw [div_one, integral_boundaryFourier_eq B hs.continuous hI hF hFI] at hnormalize
  apply hnormalize.congr'
  filter_upwards [hεpos] with ε hε
  rw [(traceCauchy_laplace_reduce B hs.continuous hI hF hε).2.2, div_div]
  rfl

end

end PathLaws.Whittaker
