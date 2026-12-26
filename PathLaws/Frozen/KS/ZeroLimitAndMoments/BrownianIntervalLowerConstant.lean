module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

namespace PathLaws.KS

/-- The constant c in the proof of `lem:R1moments`, S lines 2608–2611. -/
noncomputable def brownianIntervalLowerConstant (lambda : Ioi (0 : ℝ)) : ℝ :=
  (1 - Real.exp (-(lambda : ℝ))) / (lambda : ℝ)

end PathLaws.KS

end
