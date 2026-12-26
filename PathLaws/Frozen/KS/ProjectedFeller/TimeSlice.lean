module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Composition.MapComap
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The time slice `P_t^π` of a joint transition kernel, Proposition 2.1 (`prop:projected-feller`). -/
def timeSlice {E : Type*} [MeasurableSpace E]
    (K : Kernel (ℝ≥0 × E) E) (t : ℝ≥0) : Kernel E E :=
  K.comap (fun f => (t, f)) (measurable_const.prodMk measurable_id)

end ProjectedFeller
end PathLaws.KS
end
