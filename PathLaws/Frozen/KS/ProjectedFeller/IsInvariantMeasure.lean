module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
public import Mathlib.Probability.Kernel.Invariance
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- Invariance under every time slice in `prop:spatially-homog-convergence`,
`prop:noVshaped`, and `enu:convtomixture`. -/
def IsInvariantMeasure {E : Type*} [MeasurableSpace E]
    (K : Kernel (ℝ≥0 × E) E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ a, (timeSlice K a).Invariant μ.toMeasure

end ProjectedFeller
end PathLaws.KS
end
