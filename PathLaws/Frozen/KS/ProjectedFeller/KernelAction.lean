module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Provider.KS.ProjectedFeller.Instances
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Kernel.Defs

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The action P_t F on bounded continuous tests, Proposition 2.1(ii) (`prop:projected-feller`). -/
noncomputable def kernelAction {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K]
    (t : ℝ≥0) (F : E →ᵇ ℝ) (f : E) : ℝ :=
  have : Integrable F (K (t, f)) := F.integrable _
  ∫ f', F f' ∂K (t, f)

end ProjectedFeller
end PathLaws.KS
end
