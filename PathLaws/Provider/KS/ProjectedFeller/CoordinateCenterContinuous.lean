module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter
public import PathLaws.Provider.KS.Spaces.XBorelAux
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Evaluation at the origin in `eq:pidef` is continuous in the height topology. -/
theorem coordinateCenter_continuous_provider
    {N : ℕ} : Continuous (coordinateCenter (N := N)) :=
  continuous_pi fun i => (continuous_height_eval 0).comp (continuous_apply i)

end ProjectedFeller
end PathLaws.KS
end
