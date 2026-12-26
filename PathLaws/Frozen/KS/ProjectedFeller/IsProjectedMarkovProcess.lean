module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Frozen.KS.ProjectedFeller.Past
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The Markov property of the measurable projected process under a probability law,
with a Markov transition kernel, in `prop:projected-feller`. -/
def IsProjectedMarkovProcess
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (M : Measure (HeightTuple N × physicalSamples P Z))
    (K : Kernel (ℝ≥0 × State g) (State g)) : Prop :=
  IsProbabilityMeasure M ∧ IsMarkovKernel K ∧
    (∀ t, Measurable (process D g hD hg P Z t)) ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ A, @MeasurableSet _ (past D g hD hg P Z s) A →
      Measure.map (process D g hD hg P Z t) (M.restrict A) =
        (Measure.map (process D g hD hg P Z s) (M.restrict A)).bind (timeSlice K (t - s))

end ProjectedFeller
end PathLaws.KS
end
