module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The height vector `f + c` after adding a vector of constants, Proposition 2.1
(`prop:projected-feller`). -/
noncomputable def shift {N : ℕ} (f : HeightTuple N) (c : Fin N → ℝ) : HeightTuple N :=
  fun i => addHeightConstant (f i) (c i)

end ProjectedFeller
end PathLaws.KS
end
