module

public import PathLaws.Frozen.KS.GreenSymmetries.HeightPath
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace PathLaws.KS

/-- The corrected height `h₀(t, x) + θ x - θ²t/2` in Dunlap–Sørensen,
`eq:h_shear` (line 1010). -/
noncomputable def heightWithShearCorrection (θ : ℝ) (h : HeightPath) : HeightPath where
  toFun p := h p + θ * p.2 - θ ^ 2 / 2 * p.1.val
  continuous_toFun := by fun_prop

end PathLaws.KS

end
