module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.GeometryEvolution.HasUniquePhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The common regular-sample event for the physical solution of `eq:KPZ` using the Green function
of `eq:SHE`.
Taking the complement of a measurable hull of the exceptional set gives a measurable event. -/
noncomputable def physicalSamples
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω) : Set Ω :=
  (toMeasurable P {ω | ¬ HasUniquePhysicalEvolution (Z ω)})ᶜ

end ProjectedFeller
end PathLaws.KS
end
