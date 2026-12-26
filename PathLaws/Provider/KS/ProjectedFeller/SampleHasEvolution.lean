module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- On the regular event, the physical solution of `eq:KPZ` is unique. -/
theorem sample_has_evolution_provider
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : NormalizedGreenField Ω}
    (ω : physicalSamples P Z) : HasUniquePhysicalEvolution (Z ω.1) := by
  classical
  by_contra h
  exact ω.2 (subset_toMeasurable P _ h)

end ProjectedFeller
end PathLaws.KS
end
