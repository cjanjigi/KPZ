module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalLowerConstant
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ReciprocalIntegralEvent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianMinimumEvent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianTerminalEvent

import GaussianAnalysis.Frozen.KS.GaussianTail.MeasureRealAbsGeLeOfHasLawGaussianReal
import PathLaws.Brownian.MaximalTailAux
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftAemeasurableZero
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftHasLawIncrement
import PathLaws.Frozen.Markov.BrownianReflectionPrinciple
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem brownianIntervalLowerConstant_pos (lambda : Ioi (0 : ℝ)) :
    0 < brownianIntervalLowerConstant lambda := by
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos lambda.2))) lambda.2

private theorem brownianIntervalLowerConstant_eq_integral (lambda : Ioi (0 : ℝ)) :
    IntegrableOn (fun y => Real.exp ((lambda : ℝ) * y)) (Icc (-1) 0) ∧
      brownianIntervalLowerConstant lambda = ∫ y in Icc (-1) 0, Real.exp ((lambda : ℝ) * y) := by
  -- Integrate the drift factor by the linear change of variables in the exponential.
  have hContinuous : Continuous (fun y => Real.exp ((lambda : ℝ) * y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine ⟨hContinuous.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (ne_of_gt lambda.2), integral_exp]
  simp only [brownianIntervalLowerConstant, mul_zero, mul_neg, mul_one, Real.exp_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

private theorem reciprocalIntegralEvent_subset_brownianMinimumEvent {Ω : Type*}
    (B : Ω → C(ℝ, ℝ)) (lambda : Ioi (0 : ℝ)) (x : ℝ)
    (hx : (brownianIntervalLowerConstant lambda)⁻¹ < x) :
    reciprocalIntegralEvent B lambda x ⊆
      brownianMinimumEvent B (Real.log (brownianIntervalLowerConstant lambda * x)) := by
  let c := brownianIntervalLowerConstant lambda
  let z := Real.log (c * x)
  have hc : 0 < c := brownianIntervalLowerConstant_pos lambda
  have hxpos : 0 < x := (inv_pos.mpr hc).trans hx
  intro ω hω
  by_contra hmin
  -- Off the minimum event, the integrand dominates exp(-z) times the drift factor.
  obtain ⟨hDrift, hcIntegral⟩ := brownianIntervalLowerConstant_eq_integral lambda
  have hLower : c * Real.exp (-z) ≤ (brownianIntervalIntegral lambda (B ω)).val := by
    change brownianIntervalLowerConstant lambda * Real.exp (-z) ≤ _
    rw [hcIntegral, mul_comm, ← integral_const_mul]
    apply setIntegral_mono_on (hDrift.const_mul _) (brownianIntervalIntegral lambda (B ω)).property
      measurableSet_Icc
    intro y hy
    have hyz : -z ≤ B ω y := le_of_lt (lt_of_not_ge fun h => hmin ⟨y, hy, h⟩)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (add_le_add_left hyz _)
  -- The chosen barrier makes the lower bound equal to 1/x.
  have hBarrier : c * Real.exp (-z) = x⁻¹ := by
    dsimp only [z]
    rw [Real.exp_neg, Real.exp_log (mul_pos hc hxpos)]
    field_simp
  rw [hBarrier] at hLower
  have hIpos := (inv_pos.mpr hxpos).trans_le hLower
  have hInv := (inv_le_inv₀ hIpos (inv_pos.mpr hxpos)).mpr hLower
  exact (not_lt_of_ge (by simpa only [inv_inv] using hInv)) hω

private theorem brownianMinimumEvent_eq_twice_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0) (z : ℝ) (hz : 0 < z) :
    P (brownianMinimumEvent B z) = 2 * P {ω | B ω (-1) ≤ -z} := by
  -- Turning back time and reversing the sign turns the minimum into a positive hit.
  let Y : Ω → C(ℝ≥0, ℝ) := fun ω =>
    ⟨fun u => -(B ω (-(u : ℝ)) / Real.sqrt D),
      (((B ω).continuous.comp continuous_subtype_val.neg).div_const _).neg⟩
  have hY : IsBrownianReal (fun u ω => Y ω u) P := by
    have hneg := hB.2.2.1.neg
    simpa only [Y, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      linearDriftPath, zero_mul, sub_zero, smul_eq_mul, div_eq_inv_mul,
      Pi.neg_def] using hneg
  have hYm := brownian_continuousPath_aemeasurable P Y hY
  let W : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P.map Y, inferInstance⟩
  have hW := brownian_continuousPath_map P Y hY
  have hD : 0 < Real.sqrt D := Real.sqrt_pos.2 hB.1
  let a := z / Real.sqrt D
  have ha : 0 < a := div_pos hz hD
  have hT : (0 : ℝ≥0) < 1 := zero_lt_one
  -- Apply reflection on path space and pull the measurable events back along Y.
  have hReflection := brownian_reflection_principle W hW 1 hT a ha
  obtain ⟨τ, hτ, _, hHit, _⟩ := exists_capped_level_stop 1 a hT ha
  have hHitMeasurable : MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ u ≤ 1, a ≤ w u} :=
    hτ.measurableSpace_le _ hHit
  have hEndpointMeasurable : MeasurableSet {w : C(ℝ≥0, ℝ) | a ≤ w 1} :=
    measurableSet_le measurable_const (ContinuousMap.measurable_eval 1)
  change (P.map Y) _ = 2 * (P.map Y) _ at hReflection
  rw [Measure.map_apply_of_aemeasurable hYm hHitMeasurable,
    Measure.map_apply_of_aemeasurable hYm hEndpointMeasurable] at hReflection
  -- At reflected time u the threshold is exactly B(-u) ≤ -z.
  have hLevel (ω : Ω) (u : ℝ≥0) : a ≤ Y ω u ↔ B ω (-(u : ℝ)) ≤ -z := by
    change z / Real.sqrt D ≤ -(B ω (-(u : ℝ)) / Real.sqrt D) ↔ _
    rw [← neg_div, div_le_div_iff_of_pos_right hD]
    simpa only [neg_neg] using (neg_le_neg_iff (a := -B ω (-(u : ℝ))) (b := z)).symm
  have hMinPreimage : Y ⁻¹' {w : C(ℝ≥0, ℝ) | ∃ u ≤ 1, a ≤ w u} =
      brownianMinimumEvent B z := by
    ext ω
    change (∃ u : ℝ≥0, u ≤ 1 ∧ a ≤ Y ω u) ↔ ∃ y ∈ Icc (-1 : ℝ) 0, B ω y ≤ -z
    constructor
    · rintro ⟨u, hu, hlevel⟩
      have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
      exact ⟨-(u : ℝ), ⟨neg_le_neg hu', neg_nonpos.mpr u.2⟩, (hLevel ω u).mp hlevel⟩
    · rintro ⟨y, hy, hlevel⟩
      let u : ℝ≥0 := ⟨-y, neg_nonneg.mpr hy.2⟩
      have hu : u ≤ 1 := by
        change -y ≤ (1 : ℝ)
        linarith only [hy.1]
      refine ⟨u, hu, (hLevel ω u).mpr ?_⟩
      change B ω (- -y) ≤ -z
      simpa only [neg_neg] using hlevel
  have hEndPreimage : Y ⁻¹' {w : C(ℝ≥0, ℝ) | a ≤ w 1} = {ω | B ω (-1) ≤ -z} := by
    ext ω
    exact hLevel ω 1
  rwa [hMinPreimage, hEndPreimage] at hReflection

private theorem brownian_terminal_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0) :
    HasLaw (fun ω => B ω (-1)) (gaussianReal 0 ⟨D, hB.1.le⟩) P := by
  -- The almost-sure pinning identifies the endpoint with the increment from zero.
  have hIncrement := is_two_sided_brownian_with_drift_hasLaw_increment P B D 0 hB 0 (-1)
  have hPin := (is_two_sided_brownian_with_drift_aemeasurable_zero P B D 0 hB).2
  have hLaw := hIncrement.congr (Y := fun ω => B ω (-1)) (by
    filter_upwards [hPin] with ω hω
    rw [hω, sub_zero])
  simpa only [sub_zero, zero_mul, abs_neg, abs_one, mul_one] using hLaw

private theorem brownianTerminalEvent_eq_twice_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (D : ℝ) (hD : 0 < D)
    (hLaw : HasLaw (fun ω => B ω (-1)) (gaussianReal 0 ⟨D, hD.le⟩) P)
    (z : ℝ) (hz : 0 < z) :
    P (brownianTerminalEvent B z) = 2 * P {ω | B ω (-1) ≤ -z} := by
  -- Centered Gaussian symmetry gives the upper and lower tails the same mass.
  have hNegLaw : HasLaw (fun ω => -B ω (-1)) (gaussianReal 0 ⟨D, hD.le⟩) P := by
    simpa only [Pi.neg_def, neg_zero] using gaussianReal_neg hLaw
  have hMeasurable : MeasurableSet {u : ℝ | z ≤ u} := measurableSet_Ici
  have hLowerEvent : {ω | z ≤ -B ω (-1)} = {ω | B ω (-1) ≤ -z} := by
    ext ω
    change z ≤ -B ω (-1) ↔ B ω (-1) ≤ -z
    simpa only [neg_neg] using (neg_le_neg_iff (a := -B ω (-1)) (b := z)).symm
  have hSymmetry : P {ω | z ≤ B ω (-1)} = P {ω | B ω (-1) ≤ -z} := by
    have hEq := (hLaw.measure_eq hMeasurable).trans (hNegLaw.measure_eq hMeasurable).symm
    exact hEq.trans (congrArg P hLowerEvent)
  -- At a positive threshold the two tails are disjoint and exhaust the absolute tail.
  have hPartition : brownianTerminalEvent B z =
      {ω | B ω (-1) ≤ -z} ∪ {ω | z ≤ B ω (-1)} := by
    rw [← hLowerEvent]
    ext ω
    change z ≤ |B ω (-1)| ↔ z ≤ -B ω (-1) ∨ z ≤ B ω (-1)
    rw [le_abs, or_comm]
  have hDisjoint : Disjoint {ω | B ω (-1) ≤ -z} {ω | z ≤ B ω (-1)} := by
    refine Set.disjoint_left.mpr fun ω h₁ h₂ => ?_
    exact (not_le_of_gt (lt_trans (neg_neg_of_pos hz) hz)) (h₂.trans h₁)
  have hUpper : NullMeasurableSet {ω | z ≤ B ω (-1)} P :=
    hLaw.aemeasurable.nullMeasurableSet_preimage hMeasurable
  rw [hPartition, measure_union₀ hUpper hDisjoint.aedisjoint, hSymmetry, two_mul]

/-- The reciprocal interval-integral tail in the proof of `lem:R1moments`, with the
diffusivity-dependent Gaussian bound from KS-E36. -/
theorem brownian_intervalIntegral_reciprocal_tail_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (lambda : Ioi (0 : ℝ)) (x : ℝ) (hx : (brownianIntervalLowerConstant lambda)⁻¹ < x) :
    let z := Real.log (brownianIntervalLowerConstant lambda * x);
    P.real (reciprocalIntegralEvent B lambda x) ≤ P.real (brownianMinimumEvent B z) ∧
    P.real (brownianMinimumEvent B z) = P.real (brownianTerminalEvent B z) ∧
    P.real (brownianTerminalEvent B z) ≤
      (2 * Real.sqrt D / (z * Real.sqrt (2 * Real.pi))) * Real.exp (-(z ^ 2) / (2 * D)) := by
  let c := brownianIntervalLowerConstant lambda
  let z := Real.log (c * x)
  have hc : 0 < c := brownianIntervalLowerConstant_pos lambda
  have hz : 0 < z := Real.log_pos ((inv_lt_iff_one_lt_mul₀' hc).mp hx)
  -- The deterministic lower bound gives the first probability comparison.
  have hReciprocal : P.real (reciprocalIntegralEvent B lambda x) ≤
      P.real (brownianMinimumEvent B z) :=
    measureReal_mono (reciprocalIntegralEvent_subset_brownianMinimumEvent B lambda x hx)
  -- Reflection and endpoint symmetry identify the minimum and absolute terminal tails.
  have hLaw := brownian_terminal_hasLaw P B D hB
  have hMinimum : P.real (brownianMinimumEvent B z) = P.real (brownianTerminalEvent B z) :=
    congrArg ENNReal.toReal ((brownianMinimumEvent_eq_twice_lower_tail P B D hB z hz).trans
      (brownianTerminalEvent_eq_twice_lower_tail P B D hB.1 hLaw z hz).symm)
  refine ⟨hReciprocal, hMinimum, ?_⟩
  -- Apply the two-sided Gaussian tail with standard deviation sqrt(D).
  let σ : ℝ≥0 := ⟨Real.sqrt D, Real.sqrt_nonneg D⟩
  have hσ : 0 < σ := Real.sqrt_pos.2 hB.1
  have hσsq : (σ : ℝ) ^ 2 = D := Real.sq_sqrt hB.1.le
  have hVariance : σ ^ 2 = ⟨D, hB.1.le⟩ := NNReal.eq hσsq
  have hTail := GaussianAnalysis.measureReal_abs_ge_le_of_hasLaw_gaussianReal σ hσ
    (hVariance.symm ▸ hLaw) z hz
  have hSqrt : Real.sqrt (2 / Real.pi) * (Real.sqrt D / z) =
      2 * Real.sqrt D / (z * Real.sqrt (2 * Real.pi)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hTwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [ne_of_gt hz, ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]
    rw [hTwo, mul_comm]
  change P.real (brownianTerminalEvent B z) ≤ _
  change P.real (brownianTerminalEvent B z) ≤
    Real.sqrt (2 / Real.pi) * ((σ : ℝ) / z) * Real.exp (-(z ^ 2) / (2 * (σ : ℝ) ^ 2)) at hTail
  rw [hσsq] at hTail
  exact hSqrt ▸ hTail

end PathLaws.KS

end
