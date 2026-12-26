module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PathLaws.KS

/-- The unique zero in `lem:h_to_b`, S 2226–2227. -/
def IsUniqueZero (f : ℝ → ℝ) (b : ℝ) : Prop :=
  f b = 0 ∧ ∀ x, f x = 0 → x = b

end PathLaws.KS

end
