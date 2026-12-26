module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateStateHomeomorph

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Evaluation at the single coordinate in `enu:convtomixture`. -/
noncomputable def scalarStateHomeomorph : State (coordinateCenter (N := 1)) ≃ₜ KPZErgodicity.HeightState :=
  coordinateStateHomeomorph.trans (Homeomorph.piUnique _)

end ProjectedFeller
end PathLaws.KS
end
