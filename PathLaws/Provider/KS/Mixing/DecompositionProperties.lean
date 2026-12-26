module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
import PathLaws.Provider.KS.Mixing.DecompositionPropertiesAux

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- S Lemma 4.1, `lem:A_map`: the explicit decomposition gives a measurable
right inverse to the log-sum map on V-shaped heights. -/
theorem decomposition_properties_provider (θ : Set.Ioi (0 : ℝ)) :
    ∃ A : ↥(V θ) → ↥(X θ), Measurable A ∧
      ∀ f : ↥(V θ), mixingV (A f).1.1 (A f).1.2 = f.1 := by
  -- The explicit pair is measurable by continuity of the height coordinates.
  have hA : Measurable (decomposition θ) := measurable_decomposition θ
  -- In the log-sum, the two normalized exponential weights sum to one.
  have hright (f : ↥(V θ)) : mixingV (decomposition θ f).1.1 (decomposition θ f).1.2 = f.1 :=
    decomposition_mixing_identity θ f
  exact ⟨decomposition θ, hA, hright⟩

end PathLaws.KS

end
