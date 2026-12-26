module

public import PathLaws.Whittaker.JBoundaryParts3
import all PathLaws.Whittaker.JBoundaryParts3
import all PathLaws.Whittaker.BarnesFirst
import all PathLaws.Whittaker.CauchyFull
import all PathLaws.Whittaker.JBeta
import all PathLaws.Whittaker.JTest
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open MeasureTheory Set Filter
open PathLaws.Polymer.OCY
open scoped BigOperators Topology ContDiff ENNReal

namespace PathLaws.Whittaker

noncomputable section
/-- (J^+) isometry on the pointwise boundary of smooth compact symmetric tests, Astra (J). -/
theorem j_boundary_isometry (N : ℕ) (R : TodaState N × ℝ → ℂ) (hR : productTest N R) :
    ∃ (hi : ∀ α : ℝ, 0 < α → ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N))
      (J : TodaState (N + 1) → ℂ),
      TendstoLocallyUniformly (fun α : {r : ℝ // 0 < r} => jTransform N R α (hi α α.property))
        J (comap Subtype.val (𝓝[>] (0 : ℝ))) ∧
      (∀ (σ : Equiv.Perm (Fin (N + 2))) w, J (fun i => w (σ i)) = J w) ∧
      MemLp J 2 (sklyaninMeasure (N + 1)) ∧
      eLpNorm J 2 (sklyaninMeasure (N + 1)) = eLpNorm R 2 (spectralProduct N) := by
  classical
  obtain ⟨hi, J, C, M, _, hJ, hJlim, hsymm, hJbound⟩ := j_test_boundary N R hR
  obtain ⟨r, hr, _, hrho, hdiag⟩ := sklyanin_smooth_factor (N + 1)
  obtain ⟨A₀, hA₀⟩ := hR.1.isBounded.subset_closedBall (0 : TodaState N × ℝ)
  let A := max A₀ 1
  have hA : tsupport R ⊆ Metric.closedBall 0 A :=
    hA₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨hFourier, _, hOrt⟩ := j_pair_orthant_diagonal R hR r hr (by dsimp [A]; positivity) hA
  let L (n : ℕ) : {r : ℝ // 0 < r} := ⟨(n : ℝ) + 1, by positivity⟩
  have hL : Tendsto L atTop (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)^(N + 1)
  let Z : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  let B (n : ℕ) (p : JOuter N) :=
    ∫ v in {v : TodaState N | ∀ j, 0 ≤ v j},
      boundaryFourier (jPairAmplitude R r (L n) (0, p)) (hFourier n p) v
  let H (p : JOuter N) := c * jPairLimit R r p 0
  let W (n : ℕ) (w : TodaState (N + 1)) := jWeight N (L n) (L n).property w * ‖J w‖^2
  -- Take the regulator limit at fixed cutoff on both sides of the normalized identity.
  have hw (n : ℕ) := tendsto_j_weighted_square_integral N R hR (L n) (L n).property hi J hJ.continuous C M hJlim hJbound
  have he (n : ℕ) :
      Integrable (fun p => (jBeta (L n) (L n).property (p.2.1 - p.2.2) : ℂ) * B n p) ∧
        ((∫ w, W n w ∂sklyaninMeasure (N + 1) : ℝ) : ℂ) =
          (((N + 1).factorial : ℂ) / (Z : ℂ)^2) *
            ∫ p, (jBeta (L n) (L n).property (p.2.1 - p.2.2) : ℂ) * B n p := by
    obtain ⟨_, _, _, _, hB, hb⟩ := tendsto_j_pair_beta_integral R hR r hr (L n) (L n).property
    refine ⟨hB, ?_⟩
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hw n).2.2)
    have ht' := (hb.comp (tendsto_comap (f := (Subtype.val : {r : ℝ // 0 < r} → ℝ)))).const_mul
      (((N + 1).factorial : ℂ) / (Z : ℂ)^2)
    have : NeBot (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))) :=
      (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
        (mem_of_superset self_mem_nhdsWithin fun x hx => ⟨⟨x, hx⟩, rfl⟩)
    refine tendsto_nhds_unique ht (ht'.congr' (.of_forall fun α => ?_))
    simpa only [Function.comp_apply, integral_complex_ofReal] using
      (integral_j_weighted_cauchy R hR r hr (fun b => (hrho b).2)
      (L n) α (L n).property α.property).choose_spec.2.2.symm
  -- The expanding orthant has a uniformly small Fourier tail on the outer support.
  have hHzero (p : JOuter N) (hp : p ∉ Metric.closedBall 0 A) : H p = 0 := by
    simp only [H, jPairLimit, jPairBase_outer_zero R r hA p hp, zero_mul, mul_zero]
  have hBzero (n : ℕ) (p : JOuter N) (hp : p ∉ Metric.closedBall 0 A) : B n p = 0 := by
    simp only [B, boundaryFourier, boundaryFourierIntegrand, jPairAmplitude,
      jPairBase_outer_zero R r hA p hp, zero_mul, integral_zero]
  have hHs : tsupport H ⊆ Metric.closedBall 0 A :=
    closure_minimal (fun p hp => by by_contra hn; exact hp (hHzero p hn)) Metric.isClosed_closedBall
  have hHc : Continuous H := continuous_const.mul
    ((contDiff_jPairLimit R hR r hr).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨hHI, hHdiagI, hHlim⟩ := j_pair_beta_diagonal H hHc hHs
  have hErr := j_pair_beta_error B H L A hOrt
    (fun n p hp => by rw [hBzero n p hp, hHzero p hp, sub_self])
    (fun n => ((he n).1.sub (hHI (L n))).congr
      (ae_of_all _ fun _ => (mul_sub _ _ _).symm))
  have hLower := hErr.add (hHlim.comp hL)
  simp only [zero_add, Function.comp_apply] at hLower
  have hLower' : Tendsto (fun n => ∫ p,
      (jBeta (L n) (L n).property (p.2.1 - p.2.2) : ℂ) * B n p)
      atTop (𝓝 (∫ p : TodaState N × ℝ, H (p.1, p.2, p.2))) := by
    refine hLower.congr' (.of_forall fun n => ?_)
    simp only [mul_sub, integral_sub (he n).1 (hHI (L n)), sub_add_cancel]
  -- Fourier inversion cancels one Sklyanin normalization on the diagonal.
  have hRsq : Integrable (fun p => ‖R p‖^2) (spectralProduct N) := by
    let : IsLocallyFiniteMeasure (spectralProduct N) := spectralProduct_locallyFinite N
    have hsquare := Continuous.integrable_of_hasCompactSupport (μ := spectralProduct N)
      (hR.2.1.continuous.norm.mul hR.2.1.continuous.norm) hR.1.norm.mul_right
    exact hsquare.congr (ae_of_all _ fun p => (pow_two ‖R p‖).symm)
  let m := ∫ p, ‖R p‖^2 ∂spectralProduct N
  have hnorm : (((N + 1).factorial : ℂ) / (Z : ℂ)^2) *
      (∫ p : TodaState N × ℝ, H (p.1, p.2, p.2)) = (m : ℂ) := by
    have hρm := ENNReal.measurable_ofReal.comp (jTestDensity_smooth N).continuous.measurable
    rw [← integral_const_mul, ← integral_complex_ofReal, show spectralProduct N =
      volume.withDensity (ENNReal.ofReal ∘ jTestDensity N) from spectralProduct_eq_withDensity N,
      integral_withDensity_eq_integral_toReal_smul hρm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [H, jPairLimit_diag R r hdiag p, Function.comp_apply,
      ENNReal.toReal_ofReal (jTestDensity_nonneg N p), Complex.real_smul]
    simp only [jTestDensity]
    have hZ : (Z : ℂ) = ((N + 1).factorial : ℂ) * c := by dsimp [Z, c]; push_cast; rfl
    have hZ₀ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [Z]; positivity)
    have hCoef : ((N + 1).factorial : ℂ) / (Z : ℂ)^2 * c = 1 / (Z : ℂ) := by
      field_simp
      exact hZ.symm
    change (((N + 1).factorial : ℂ) / (Z : ℂ)^2) * (c * ↑(rho p.1 * ‖R p‖^2)) =
      (↑(rho p.1 / Z) : ℂ) * ↑(‖R p‖^2)
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    rw [← mul_assoc, hCoef]
    ring
  have hlim := (hLower'.const_mul (((N + 1).factorial : ℂ) / (Z : ℂ)^2)).congr'
    (.of_forall fun n => (he n).2.symm)
  rw [hnorm] at hlim
  have hlimReal := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hlimReal' : Tendsto (fun n => ∫ w, W n w ∂sklyaninMeasure (N + 1)) atTop (𝓝 m) := by
    change Tendsto (fun n => (↑(∫ w, W n w ∂sklyaninMeasure (N + 1) : ℝ) : ℂ).re) atTop
      (𝓝 ((m : ℂ).re)) at hlimReal
    simpa only [Complex.ofReal_re] using hlimReal
  -- Fatou gives square integrability, then dominated convergence removes the cutoff.
  obtain ⟨hJsq, hnormsq⟩ := integrable_sq_of_j_weight_limit N J hJ.continuous m atTop L hL
    (fun n => (hw n).2.1) hlimReal'
  have hJ₂ : MemLp J 2 (sklyaninMeasure (N + 1)) :=
    (integrable_norm_rpow_iff hJ.continuous.aestronglyMeasurable (by norm_num) (by simp)).mp
      (by simpa [Real.rpow_natCast] using hJsq)
  have hR₂ : MemLp R 2 (spectralProduct N) :=
    (integrable_norm_rpow_iff hR.2.1.continuous.aestronglyMeasurable (by norm_num) (by simp)).mp
      (by simpa [Real.rpow_natCast] using hRsq)
  refine ⟨hi, J, hJlim, hsymm, hJ₂, ?_⟩
  rw [← ofReal_lpNorm hJ₂, ← ofReal_lpNorm hR₂,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hJ₂.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hR₂.aestronglyMeasurable]
  simpa [Real.rpow_natCast, m] using congrArg (fun x : ℝ => ENNReal.ofReal (x ^ (2 : ℝ)⁻¹)) hnormsq



end

end PathLaws.Whittaker
