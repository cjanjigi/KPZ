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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The average in `eq:hunderlinesconverging` respects diagonal shifts. -/
theorem commonCenter_equivariant_provider (f : HeightTuple 2) (c : Fin 2 → ℝ)
    (hc : c ∈ diagonalConstants) : commonCenter (shift f c) = commonCenter f + c := by
  change c 0 = c 1 at hc
  funext i
  change ((f 0).1 0 + c 0 + ((f 1).1 0 + c 1)) / 2 =
    ((f 0).1 0 + (f 1).1 0) / 2 + c i
  have hi : c i = c 1 := by
    fin_cases i
    · exact hc
    · rfl
  rw [hc, hi]
  ring

end ProjectedFeller
end PathLaws.KS
end
