-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarKernel
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarRandomTimeLaw
public import Mathlib.Probability.Kernel.Invariance
public import PathLaws.Provider.KS.ProjectedFeller.Instances
import PathLaws.Provider.KS.ProjectedFeller.CoordinateCenterOccupationLimitInvariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Pinned scalar occupation limits are invariant in `enu:convtomixture`.
Transport the occupation identity to `HeightState` and apply the general limit lemma. -/
theorem coordinateCenter_occupation_limit_invariant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (ν : ProbabilityMeasure (HeightTuple 1)) (T : ℕ → Ioi (0 : ℝ))
    (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure KPZErgodicity.HeightState)
    (hlim : Tendsto (fun n => pinnedScalarRandomTimeLaw P Z W hW hZ ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure (pinnedScalarKernel P Z W hW hZ) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.coordinateCenter_occupation_limit_invariant_provider P Z W hW hZ ν T hT μ hlim
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
