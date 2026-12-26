module

public import PathLaws.Frozen.KS.GreenSymmetries.HeightPath
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace PathLaws.KS

/-- The height in the moving frame `hθ(t, x - θ t)` in Dunlap–Sørensen,
`eq:h_shear` (line 1010). -/
noncomputable def heightInShearedFrame (θ : ℝ) (h : HeightPath) : HeightPath :=
  h.comp ⟨fun p => (p.1, p.2 - θ * p.1.val), by fun_prop⟩

end PathLaws.KS

end
