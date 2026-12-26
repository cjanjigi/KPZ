module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

namespace PathLaws.KS

/-- A bounded interval of positive intrinsic length in `lem:chaining`, S 2575–2576. -/
def chainingSide (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ BddBelow I ∧ BddAbove I ∧ 0 < sSup I - sInf I

end PathLaws.KS

end
