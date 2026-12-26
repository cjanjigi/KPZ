module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common center `J` in the proof of Proposition 4.3,
`eq:hunderlinesconverging`. KS-E28 uses the sum of the two heights at zero. -/
noncomputable def commonCenter (f : HeightTuple 2) : Fin 2 → ℝ :=
  fun _ => ((f 0).1 0 + (f 1).1 0) / 2

end ProjectedFeller
end PathLaws.KS
end
