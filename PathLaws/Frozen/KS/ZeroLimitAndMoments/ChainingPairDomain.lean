module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingRectangle

@[expose] public section

namespace PathLaws.KS

/-- The admissible pair domain in `lem:chaining`, S 2585–2592. -/
def chainingPairDomain {d : ℕ} {I : Fin d → Set ℝ} (r : Fin d → ℝ)
    (p q : ↥(chainingRectangle I)) : Prop :=
  ∀ i, 0 < |q.val i - p.val i| ∧ |q.val i - p.val i| ≤ r i

end PathLaws.KS

end
