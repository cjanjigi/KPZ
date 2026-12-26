module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalLowerConstant
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ReciprocalIntegralEvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftAemeasurableZero
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftHasLawIncrement
import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianMinimumEvent
import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianTerminalEvent
import PathLaws.Frozen.Markov.BrownianReflectionPrinciple
import PathLaws.Brownian.MaximalTailAux
import PathLaws.Markov.CappedHit
import GaussianAnalysis.Frozen.KS.GaussianTail.MeasureRealAbsGeLeOfHasLawGaussianReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The constant given by integrating the deterministic tilt in `lem:R1moments`
is positive for every positive tilt. -/
theorem brownianIntervalLowerConstant_pos (lambda : Ioi (0 : ℝ)) :
    0 < brownianIntervalLowerConstant lambda :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos lambda.property)))
    lambda.property

private theorem reciprocalIntegralEvent_subset_brownianMinimumEvent {Ω : Type*}
    (B : Ω → C(ℝ, ℝ)) (lambda : Ioi (0 : ℝ)) (x : ℝ)
    (hx : (brownianIntervalLowerConstant lambda)⁻¹ < x) :
    reciprocalIntegralEvent B lambda x ⊆
      brownianMinimumEvent B (Real.log (brownianIntervalLowerConstant lambda * x)) := by
  let c := brownianIntervalLowerConstant lambda
  let z := Real.log (c * x)
  have hc : 0 < c := brownianIntervalLowerConstant_pos lambda
  have hxpos : 0 < x := (inv_pos.mpr hc).trans hx
  intro ω hrec
  by_contra hmin
  -- Integrate the deterministic tilt over the unit interval to get c.
  have htilt : (∫ y in Icc (-1 : ℝ) 0, Real.exp ((lambda : ℝ) * y)) = c := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_mul_left (f := Real.exp) lambda.property.ne',
      integral_exp]
    simp [c, brownianIntervalLowerConstant, div_eq_mul_inv, mul_comm]
  -- Off the minimum event, the integrand dominates the tilt times exp(-z).
  have hlow : c * Real.exp (-z) ≤ (brownianIntervalIntegral lambda (B ω)).val := by
    have hi : IntegrableOn (fun y : ℝ => Real.exp (-z) * Real.exp ((lambda : ℝ) * y))
        (Icc (-1) 0) :=
      (show Continuous (fun y : ℝ => Real.exp (-z) * Real.exp ((lambda : ℝ) * y)) by
        fun_prop).continuousOn.integrableOn_compact isCompact_Icc
    calc
      _ = ∫ y in Icc (-1 : ℝ) 0, Real.exp (-z) * Real.exp ((lambda : ℝ) * y) := by
        rw [integral_const_mul, htilt, mul_comm]
      _ ≤ _ := setIntegral_mono_on hi (brownianIntervalIntegral lambda (B ω)).property
        measurableSet_Icc fun y hy => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (add_le_add_left
            (le_of_lt (lt_of_not_ge fun h => hmin ⟨y, hy, h⟩)) _)
  -- At the logarithmic threshold, the lower bound is exactly 1 / x.
  have heq : c * Real.exp (-z) = x⁻¹ := by
    dsimp only [z]
    rw [Real.exp_neg, Real.exp_log (mul_pos hc hxpos), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  rw [heq] at hlow
  change x < (brownianIntervalIntegral lambda (B ω)).val⁻¹ at hrec
  exact (not_lt_of_ge ((inv_le_inv₀ ((inv_pos.mpr hxpos).trans_le hlow)
    (inv_pos.mpr hxpos)).mpr hlow)) (by simpa only [inv_inv] using hrec)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measure_brownianMinimumEvent_eq_two_lower
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0) (z : ℝ) (hz : 0 < z) :
    P (brownianMinimumEvent B z) = 2 * P {ω | B ω (-1) ≤ -z} := by
  -- The normalized negative-time half-path, with its sign reversed, is Brownian.
  let V (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun u => -(Real.sqrt D)⁻¹ * B ω (-(u : ℝ)), by fun_prop⟩
  have hV : IsBrownianReal (fun u ω => V ω u) P := by
    convert hB.2.2.1.neg using 1
    funext u ω
    change -(Real.sqrt D)⁻¹ * B ω (-(u : ℝ)) =
      -((Real.sqrt D)⁻¹ * (B ω (-(u : ℝ)) - 0 * -(u : ℝ)))
    rw [zero_mul, sub_zero, neg_mul]
  have hm := brownian_continuousPath_aemeasurable P V hV
  let W : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P.map V, inferInstance⟩
  let a := z / Real.sqrt D
  have hs := Real.sqrt_pos.mpr hB.1
  -- Apply reflection to the image law and pull back both measurable events.
  have ha := div_pos hz hs
  obtain ⟨_, hτ, _, hlevel, _⟩ := exists_capped_level_stop 1 a zero_lt_one ha
  have href := brownian_reflection_principle W (brownian_continuousPath_map P V hV)
    1 zero_lt_one a ha
  change (P.map V) _ = 2 * (P.map V) _ at href
  rw [Measure.map_apply_of_aemeasurable hm (hτ.measurableSpace_le _ hlevel),
    Measure.map_apply_of_aemeasurable hm
      (measurableSet_le measurable_const (ContinuousMap.measurable_eval (Y := ℝ) 1))] at href
  have heval (ω : Ω) (u : ℝ≥0) :
      a ≤ V ω u ↔ B ω (-(u : ℝ)) ≤ -z := by
    change z / Real.sqrt D ≤ -(Real.sqrt D)⁻¹ * B ω (-(u : ℝ)) ↔ _
    rw [neg_mul, inv_mul_eq_div, ← neg_div, div_le_div_iff_of_pos_right hs, le_neg]
  have hhit : V ⁻¹' {w | ∃ u ≤ (1 : ℝ≥0), a ≤ w u} = brownianMinimumEvent B z := by
    ext ω
    change (∃ u ≤ (1 : ℝ≥0), a ≤ V ω u) ↔ ∃ y ∈ Icc (-1 : ℝ) 0, B ω y ≤ -z
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨-(u : ℝ), ⟨neg_le_neg (show (u : ℝ) ≤ 1 from hu),
        neg_nonpos.mpr u.property⟩, (heval ω u).mp h⟩
    · rintro ⟨y, hy, h⟩
      let u : ℝ≥0 := ⟨-y, neg_nonneg.mpr hy.2⟩
      refine ⟨u, ?_, (heval ω u).mpr ?_⟩
      · change -y ≤ 1
        linarith only [hy.1]
      · change B ω (-(-y)) ≤ -z
        rwa [neg_neg]
  have hterminal : V ⁻¹' {w | a ≤ w 1} = {ω | B ω (-1) ≤ -z} := by
    ext ω
    exact heval ω 1
  rwa [hhit, hterminal] at href

private theorem measure_brownianTerminalEvent_eq_two_lower
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (σ : ℝ≥0) (hlaw : HasLaw (fun ω => B ω (-1)) (gaussianReal 0 (σ ^ 2)) P)
    (z : ℝ) (hz : 0 < z) :
    P (brownianTerminalEvent B z) = 2 * P {ω | B ω (-1) ≤ -z} := by
  -- Symmetry of the centered terminal law gives equal masses to the two disjoint tails.
  have hneg := gaussianReal_neg hlaw
  rw [neg_zero] at hneg
  have hsym : P {ω | z ≤ B ω (-1)} = P {ω | B ω (-1) ≤ -z} := by
    have h := (hlaw.measure_eq (p := fun t => z ≤ t) measurableSet_Ici).trans
      (hneg.measure_eq (p := fun t => z ≤ t) measurableSet_Ici).symm
    simpa only [Pi.neg_apply, le_neg] using h
  have habs : brownianTerminalEvent B z =
      {ω | z ≤ B ω (-1)} ∪ {ω | B ω (-1) ≤ -z} := by
    ext ω
    change z ≤ |B ω (-1)| ↔ z ≤ B ω (-1) ∨ B ω (-1) ≤ -z
    rw [le_abs, le_neg]
  have hd : Disjoint {ω | z ≤ B ω (-1)} {ω | B ω (-1) ≤ -z} := by
    rw [disjoint_left]
    intro ω h₁ h₂
    change z ≤ B ω (-1) at h₁
    change B ω (-1) ≤ -z at h₂
    linarith only [h₁, h₂, hz]
  have hm : NullMeasurableSet {ω | B ω (-1) ≤ -z} P :=
    nullMeasurableSet_le hlaw.aemeasurable aemeasurable_const
  rw [habs, measure_union₀ hm hd.aedisjoint, hsym, two_mul]

/-- The reciprocal tail in `lem:R1moments` with KS-E36's diffusivity correction.
The path minimum is reflected to the Gaussian terminal tail via
`PathLaws.brownian_reflection_principle` and bounded by
`GaussianAnalysis.measureReal_abs_ge_le_of_hasLaw_gaussianReal`. -/
theorem measure_reciprocalIntegralEvent_le
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (lambda : Ioi (0 : ℝ)) (x : ℝ) (hx : (brownianIntervalLowerConstant lambda)⁻¹ < x) :
    let z := Real.log (brownianIntervalLowerConstant lambda * x)
    P (reciprocalIntegralEvent B lambda x) ≤ ENNReal.ofReal
      (Real.sqrt (2 / Real.pi) * (Real.sqrt D / z) * Real.exp (-(z ^ 2) / (2 * D))) := by
  let z := Real.log (brownianIntervalLowerConstant lambda * x)
  change _ ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (Real.sqrt D / z) *
    Real.exp (-(z ^ 2) / (2 * D)))
  have hc := brownianIntervalLowerConstant_pos lambda
  have hz : 0 < z := Real.log_pos (by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ hc).mp hx)
  let σ : ℝ≥0 := ⟨Real.sqrt D, Real.sqrt_nonneg _⟩
  have hσ : 0 < σ := Real.sqrt_pos.mpr hB.1
  have hσsq : (σ : ℝ) ^ 2 = D := Real.sq_sqrt hB.1.le
  -- The pin at zero identifies the terminal value with the zero-to-minus-one increment.
  have hlaw : HasLaw (fun ω => B ω (-1)) (gaussianReal 0 (σ ^ 2)) P := by
    have hi := is_two_sided_brownian_with_drift_hasLaw_increment P B D 0 hB 0 (-1)
    have hz₀ := (is_two_sided_brownian_with_drift_aemeasurable_zero P B D 0 hB).2
    have hv : (⟨D * |(-1 : ℝ) - 0|, mul_nonneg hB.1.le (abs_nonneg _)⟩ : ℝ≥0) = σ ^ 2 := by
      apply NNReal.eq
      change D * |(-1 : ℝ) - 0| = (σ : ℝ) ^ 2
      rw [hσsq]
      norm_num
    rw [zero_mul, hv] at hi
    apply hi.congr
    filter_upwards [hz₀] with ω hω
    rw [hω, sub_zero]
  have htail := GaussianAnalysis.measureReal_abs_ge_le_of_hasLaw_gaussianReal σ hσ hlaw z hz
  rw [hσsq] at htail
  calc
    _ ≤ P (brownianMinimumEvent B z) :=
      measure_mono (reciprocalIntegralEvent_subset_brownianMinimumEvent B lambda x hx)
    _ = P (brownianTerminalEvent B z) :=
      (measure_brownianMinimumEvent_eq_two_lower P B D hB z hz).trans
        (measure_brownianTerminalEvent_eq_two_lower P B σ hlaw z hz).symm
    _ ≤ _ := by
      rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal htail

end PathLaws.KS

end
