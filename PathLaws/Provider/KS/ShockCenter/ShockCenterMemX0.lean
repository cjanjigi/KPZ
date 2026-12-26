module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.Spaces.SpatialCenterX0

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The shock center belongs to X₀ by spatial centering (S, eq. `eq:piShdef`, lines 1147–1154). -/
theorem shockCenter_mem_X0_provider (θ : Set.Ioi (0 : ℝ))
    (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) :
    shockCenter θ p hp ∈ X0 θ := by
  -- Shock centering is spatial centering at the shock zero.
  change spatialCenterPair (shockZero θ p hp) p ∈ X0 θ
  exact spatialCenter_X0 θ (shockZero θ p hp) p hp

end PathLaws.KS

end
