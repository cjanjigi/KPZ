-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateX
import PathLaws.Provider.KS.ShockCenter.ShockCenterSpatialTranslate

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Spatial translation subtracts the shift from the crossing coordinate and
preserves the shock-centered pair (S, `eq:h_shift1`, lines 1252–1255).
Evaluate the translated difference at the displaced zero, apply uniqueness,
then substitute into the centering formula. -/
theorem shockCenter_spatialTranslate (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (hp : p ∈ X θ) (a : ℝ) :
    let q := spatialTranslatePair a p
    let hq : q ∈ X θ := spatialTranslate_X θ a p hp
    shockZero θ q hq = shockZero θ p hp - a ∧
      shockCenter θ q hq = shockCenter θ p hp :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shockCenter_spatialTranslate_provider θ p hp a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
