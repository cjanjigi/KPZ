module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenter
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateStateHomeomorph
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The measurable equivalence of the same carriers in `eq:pidef`. -/
noncomputable def coordinateStateEquiv
    {N : ℕ} :
    State (coordinateCenter (N := N)) ≃ᵐ (Fin N → KPZErgodicity.HeightState) :=
  coordinateStateHomeomorph.toMeasurableEquiv

end ProjectedFeller
end PathLaws.KS
end
