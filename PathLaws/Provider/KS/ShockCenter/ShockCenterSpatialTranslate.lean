module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.Spaces.SpatialTranslatePair
import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateX

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Spatial translation displaces the shock zero and preserves shock centering
(S, `eq:h_shift1`, Lemma 2.16). -/
theorem shockCenter_spatialTranslate_provider (θ : Set.Ioi (0 : ℝ))
    (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) (a : ℝ) :
    let q := spatialTranslatePair a p
    let hq : q ∈ X θ := spatialTranslate_X θ a p hp
    shockZero θ q hq = shockZero θ p hp - a ∧
      shockCenter θ q hq = shockCenter θ p hp := by
  let q := spatialTranslatePair a p
  let hq : q ∈ X θ := spatialTranslate_X θ a p hp
  -- The translated difference vanishes at the displaced original zero.
  have hz := (shockZero_spec θ p hp).1
  have huniq := (shockZero_spec θ q hq).2
  have hzero : shockZero θ q hq = shockZero θ p hp - a := by
    symm
    apply huniq
    change p.2.1 (a + (shockZero θ p hp - a)) -
      p.1.1 (a + (shockZero θ p hp - a)) = 0
    simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate,
      sub_add_cancel] using hz
  constructor
  · exact hzero
  -- Substitute the displaced zero into both centering formulas.
  · change spatialCenterPair (shockZero θ q hq) q =
      spatialCenterPair (shockZero θ p hp) p
    rw [hzero]
    apply Prod.ext
    · apply Subtype.ext
      funext x
      simp only [q, spatialCenterPair, spatialCenterHeight,
        spatialCenter, spatialTranslatePair, spatialTranslateHeight,
        spatialTranslate]
      simp only [show a + (shockZero θ p hp - a + x) = shockZero θ p hp + x by ring,
        show a + (shockZero θ p hp - a) = shockZero θ p hp by ring]
    · apply Subtype.ext
      funext x
      simp only [q, spatialCenterPair, spatialCenterHeight,
        spatialCenter, spatialTranslatePair, spatialTranslateHeight,
        spatialTranslate]
      simp only [show a + (shockZero θ p hp - a + x) = shockZero θ p hp + x by ring,
        show a + (shockZero θ p hp - a) = shockZero θ p hp by ring]

end PathLaws.KS

end
