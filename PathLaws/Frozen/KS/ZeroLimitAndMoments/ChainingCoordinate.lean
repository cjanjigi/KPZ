module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace PathLaws.KS

/-- The coordinate vector eᵢ in `lem:chaining`, S 2579–2585. -/
noncomputable def chainingCoordinate {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

end PathLaws.KS

end
