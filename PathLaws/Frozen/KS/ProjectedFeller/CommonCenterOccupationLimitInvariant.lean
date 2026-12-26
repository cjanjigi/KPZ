-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenter
public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterKernel
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterRandomTimeLaw
public import Mathlib.Probability.Kernel.Invariance
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.CommonCenterOccupationLimitInvariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Occupation limits for the common-centered pair are invariant in `prop:noVshaped`
after `eq:hunderlinesconverging`, with KS-E28.
Proof outline: apply the occupation-limit lemma to the common-center Feller semigroup. -/
theorem commonCenter_occupation_limit_invariant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (ν : ProbabilityMeasure (HeightTuple 2)) (T : ℕ → Ioi (0 : ℝ))
    (hTmono : Monotone T) (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure (State commonCenter))
    (hlim : Tendsto (fun n => commonCenterRandomTimeLaw P Z W hW hZ ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure (commonCenterKernel P Z W hW hZ) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.commonCenter_occupation_limit_invariant_provider P Z W hW hZ ν T hTmono hT μ hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
