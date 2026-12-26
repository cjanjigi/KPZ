module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Set

namespace PathLaws.KS

/-- The finite locus for the deviation envelope in `eq:Mdef`, S lines 2221–2225. -/
def deviationFiniteLocus (θ ε : ℝ) : Set (ℝ → ℝ) :=
  {J | BddAbove (range (fun x : ℝ => |J x - J 0 - 2 * θ * x| - ε * |x|))}

end PathLaws.KS

end
