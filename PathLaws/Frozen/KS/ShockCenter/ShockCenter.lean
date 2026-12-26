module

public import PathLaws.Frozen.KS.ShockCenter.ShockZero
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Shock centering π_Sh[f] (S, `eq:piShdef`, lines 1147–1154). -/
noncomputable def shockCenter (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (hp : p ∈ X θ) : ↥ckpz × ↥ckpz :=
  spatialCenterPair (shockZero θ p hp) p


end PathLaws.KS

end
