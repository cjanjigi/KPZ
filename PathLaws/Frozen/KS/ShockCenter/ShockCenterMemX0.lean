-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Provider.KS.ShockCenter.ShockCenterMemX0

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Shock centering lands in 𝒳₀(θ) (S, `eq:piShdef`, lines 1147–1154).
Apply `spatialCenter_X0` at the crossing coordinate. -/
theorem shockCenter_mem_X0 (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) :
    shockCenter θ p hp ∈ X0 θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shockCenter_mem_X0_provider θ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
