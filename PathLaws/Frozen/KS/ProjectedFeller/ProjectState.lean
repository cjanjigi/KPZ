module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.Project
public import PathLaws.Frozen.KS.ProjectedFeller.State

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The projection `π[f]` valued in `E_g`, Proposition 2.1 (`prop:projected-feller`),
with KS-E7 and the author's equivariance ruling for KS-E8. -/
noncomputable def projectState {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c)
    (f : HeightTuple N) : State g :=
  ⟨project g f, (hg f (-g f) (D.neg_mem (hD f))).trans (add_neg_cancel _)⟩

end ProjectedFeller
end PathLaws.KS
end
