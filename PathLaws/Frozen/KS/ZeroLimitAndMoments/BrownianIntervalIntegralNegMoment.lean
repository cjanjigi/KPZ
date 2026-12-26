-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalIntegral
import PathLaws.Provider.KS.ZeroLimitAndMoments.BrownianIntervalIntegralNegMoment

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- `lem:R1moments` (Lemma A.2), S lines 2599–2620. For positive diffusivity D
and positive α and lambda, the reciprocal interval integral has finite α-moment.
Measurability follows by integrating the jointly measurable path evaluation.
The KS-E36 tail decays faster than any inverse power, so the layer-cake
integral for the moment converges. -/
theorem brownian_intervalIntegral_negMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (α : ℝ) (hα : 0 < α) (lambda : Ioi (0 : ℝ)) :
    Integrable (fun ω => (brownianIntervalIntegral lambda (B ω)).val ^ (-α)) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.brownian_intervalIntegral_negMoment_provider P B D hB α hα lambda
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
