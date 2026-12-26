module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PathLaws.KS

/-- The path condition `enu:cont`, S 2210–2211. -/
def IsContinuousIncreasing (f : ℝ → ℝ) : Prop := Continuous f ∧ StrictMono f

end PathLaws.KS

end
