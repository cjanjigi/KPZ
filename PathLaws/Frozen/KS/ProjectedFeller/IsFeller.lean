module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.KernelAction
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The bounded continuous test preservation in Proposition 2.1(ii) (`prop:projected-feller`). -/
def IsFeller {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] : Prop :=
  ∀ t (F : E →ᵇ ℝ), ∃ G : E →ᵇ ℝ, ∀ f, G f = kernelAction K t F f

end ProjectedFeller
end PathLaws.KS
end
