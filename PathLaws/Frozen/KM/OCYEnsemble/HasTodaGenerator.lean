module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import PathLaws.Frozen.KM.OCYEnsemble.TodaGeneratorValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def has_toda_generator (N : ℕ) (ψ : TodaState N → ℝ)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  ∀ (x : TodaState N) (f : TodaState N → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ t : ℝ≥0, Integrable f (K t x)) ∧
    ∃ r : ℝ, toda_generator_value N ψ f x r ∧
      HasDerivWithinAt (fun t : ℝ => ∫ y, f y ∂K t.toNNReal x) r (Set.Ici 0) 0

end PathLaws.Polymer.OCY

end
