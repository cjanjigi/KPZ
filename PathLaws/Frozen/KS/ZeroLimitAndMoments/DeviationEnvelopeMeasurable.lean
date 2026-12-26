-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsDeviationEnvelopeValue
import PathLaws.Provider.KS.ZeroLimitAndMoments.DeviationEnvelopeMeasurable

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- At a fixed time the envelope in `eq:Mdef`, S lines 2221–2225, has a measurable version.
Take the countable supremum of extended nonnegative rational deviations (the value at zero
is zero), then take its real value and use the rational formula on the finite event. -/
theorem deviationEnvelope_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (θ ε : ℝ) (hε : 0 < ε) (hJ : ∀ x, Measurable (J x))
    (hContinuous : ∀ᵐ ω ∂P, Continuous (fun x => J x ω))
    (hSlope : ∀ᵐ ω ∂P, hasTwoEndSlopes (2 * θ) (fun x => J x ω)) :
    ∃ M : Ω → ℝ, Measurable M ∧
      ∀ᵐ ω ∂P, IsDeviationEnvelopeValue θ ε (fun x => J x ω) (M ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.deviationEnvelope_measurable_provider P J θ ε hε hJ hContinuous hSlope
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
