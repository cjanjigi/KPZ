module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace PathLaws.KS

/-- The terminal event in `lem:R1moments`, S 2612–2614 and KS-E36. -/
def brownianTerminalEvent {Ω : Type*} (B : Ω → C(ℝ, ℝ)) (z : ℝ) : Set Ω :=
  {ω | z ≤ |B ω (-1)|}

end PathLaws.KS

end
