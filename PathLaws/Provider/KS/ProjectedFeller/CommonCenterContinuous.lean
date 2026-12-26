module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenter
public import PathLaws.Provider.KS.Spaces.XBorelAux
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common center in `eq:hunderlinesconverging` is continuous. -/
theorem commonCenter_continuous_provider : Continuous commonCenter :=
  continuous_pi fun _ => (((continuous_height_eval 0).comp (continuous_apply 0)).add
    ((continuous_height_eval 0).comp (continuous_apply 1))).div_const 2

end ProjectedFeller
end PathLaws.KS
end
