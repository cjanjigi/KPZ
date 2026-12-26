module

public import PathLaws.Frozen.KS.VShapeLimits.EvolvedPair
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity Set

/-- The coordinatewise pinning π₀[h(t, ·)] of the physical pair
(S, `eq:pidef` and `eq:convergetofbar`). -/
def pinnedEvolvedPair (H : PhysicalHeightEvolution) (p : HeightProfile × HeightProfile)
    (s t : ℝ) (hst : s ≤ t) : HeightState × HeightState :=
  (spatialCenterPinned 0 (evolvedPair H p s t hst).1,
    spatialCenterPinned 0 (evolvedPair H p s t hst).2)

end PathLaws.KS

end
