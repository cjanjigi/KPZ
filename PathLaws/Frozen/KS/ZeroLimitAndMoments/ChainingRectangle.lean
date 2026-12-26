module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

namespace PathLaws.KS

/-- The rectangle T in `lem:chaining`, S lines 2576–2578. -/
def chainingRectangle {d : ℕ} (I : Fin d → Set ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ I

end PathLaws.KS

end
