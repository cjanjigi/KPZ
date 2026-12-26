module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open Set

namespace PathLaws.KS

/-- The minimum event in `lem:R1moments`, S 2611–2614. -/
def brownianMinimumEvent {Ω : Type*} (B : Ω → C(ℝ, ℝ)) (z : ℝ) : Set Ω :=
  {ω | ∃ y ∈ Icc (-1 : ℝ) 0, B ω y ≤ -z}

end PathLaws.KS

end
