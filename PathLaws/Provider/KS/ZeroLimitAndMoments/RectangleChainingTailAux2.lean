module

public import PathLaws.Provider.KS.ZeroLimitAndMoments.RectangleChainingTailAux

@[expose] public section

namespace PathLaws.KS
open Set

/-- Coordinate projection for the rectangle rescaling step of `lem:chaining`. -/
theorem rectangleChaining_projIcc_sub_le (a b x y : ℝ) (hab : a ≤ b) (hxy : x ≤ y) :
    let p := (Set.projIcc a b hab x : ℝ)
    let q := (Set.projIcc a b hab y : ℝ)
    0 ≤ q - p ∧ q - p ≤ y - x := by
  dsimp only
  have hmono : (Set.projIcc a b hab x : ℝ) ≤ (Set.projIcc a b hab y : ℝ) := by
    exact Set.monotone_projIcc hab hxy
  have h := (LipschitzWith.projIcc hab).dist_le_mul y x
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hxy)] using And.intro (sub_nonneg.mpr hmono) h


end PathLaws.KS

end
