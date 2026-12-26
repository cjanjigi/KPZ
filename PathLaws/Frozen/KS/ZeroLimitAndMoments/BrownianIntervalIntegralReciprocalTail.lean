-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalLowerConstant
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ReciprocalIntegralEvent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianMinimumEvent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianTerminalEvent
import PathLaws.Provider.KS.ZeroLimitAndMoments.BrownianIntervalIntegralReciprocalTail

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The reciprocal tail in the proof of `lem:R1moments`, S lines 2608–2619, corrected
by KS-E36. Off the minimum event the integral is bounded below by c exp(-z).
Apply `PathLaws.brownian_reflection_principle` to the sign-reversed,
normalized negative-time half-path via its law on continuous paths, then pull the
events back to the original probability space. The almost-sure pin at zero and
`PathLaws.is_two_sided_brownian_with_drift_hasLaw_increment` give the centered
Gaussian law of B(-1) with variance D. Symmetry turns the doubled one-sided tail
into the absolute tail bounded by
`GaussianAnalysis.measureReal_abs_ge_le_of_hasLaw_gaussianReal`. -/
theorem brownian_intervalIntegral_reciprocal_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (lambda : Ioi (0 : ℝ)) (x : ℝ) (hx : (brownianIntervalLowerConstant lambda)⁻¹ < x) :
    let z := Real.log (brownianIntervalLowerConstant lambda * x);
    P.real (reciprocalIntegralEvent B lambda x) ≤ P.real (brownianMinimumEvent B z) ∧
    P.real (brownianMinimumEvent B z) = P.real (brownianTerminalEvent B z) ∧
    P.real (brownianTerminalEvent B z) ≤
      (2 * Real.sqrt D / (z * Real.sqrt (2 * Real.pi))) * Real.exp (-(z ^ 2) / (2 * D)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.brownian_intervalIntegral_reciprocal_tail_provider P B D hB lambda x hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
