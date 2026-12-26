-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenter
public import PathLaws.Frozen.KS.ProjectedFeller.DiagonalConstants
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PathLaws.Provider.KS.ProjectedFeller.CommonCenterEquivariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The average in `eq:hunderlinesconverging` respects diagonal shifts. -/
theorem commonCenter_equivariant (f : HeightTuple 2) (c : Fin 2 → ℝ)
    (hc : c ∈ diagonalConstants) : commonCenter (shift f c) = commonCenter f + c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.ProjectedFeller.commonCenter_equivariant_provider f c hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ProjectedFeller
end PathLaws.KS
end
-- FROZEN_ANCHOR_SUFFIX_END
