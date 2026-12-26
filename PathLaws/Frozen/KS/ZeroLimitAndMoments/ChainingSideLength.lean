module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

namespace PathLaws.KS

/-- A bounded interval with specified positive length in `lem:chaining`, S 2575–2576. -/
def chainingSideLength (I : Set ℝ) (b : ℝ) : Prop :=
  I.OrdConnected ∧ BddBelow I ∧ BddAbove I ∧ b = sSup I - sInf I ∧ 0 < b

end PathLaws.KS

end
