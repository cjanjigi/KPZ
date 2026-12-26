module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace PathLaws.KS

/-- Continuous height paths on `ℝ₊ × ℝ` in Dunlap–Sørensen,
`eq:h_shear` (lines 1005–1010), including the initial time as in KS-E11. -/
abbrev HeightPath := C(Set.Ici (0 : ℝ) × ℝ, ℝ)

end PathLaws.KS

end
