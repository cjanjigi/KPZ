module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Provider.KS.ProjectedFeller.SampleHasEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The physical evolution `H_{s,t}f` for a height vector in the proof of
Proposition 2.1 (`prop:projected-feller`), using the same Green sample in every coordinate (KS-E9). -/
noncomputable def evolve
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} {Z : NormalizedGreenField Ω}
    (ω : physicalSamples P Z) (st : {st : ℝ × ℝ // st.1 ≤ st.2})
    (f : HeightTuple N) : HeightTuple N :=
  fun i => physicalEvolution (Z ω.1) (sample_has_evolution_provider ω) (f i, st)

end ProjectedFeller
end PathLaws.KS
end
