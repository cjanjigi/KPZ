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

/-- The evaluation vector `g[f]_i=f_i(0)` for the coordinatewise `π₀`,
`eq:pidef`, applied in Proposition 2.1 (`prop:projected-feller`). -/
def coordinateCenter {N : ℕ} (f : HeightTuple N) : Fin N → ℝ :=
  fun i => (f i).1 0

end ProjectedFeller
end PathLaws.KS
end
