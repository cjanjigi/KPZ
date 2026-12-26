module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity Set

/-- The pinned physical profile π₀[h] (S, `eq:pidef` and `thm:asconvergence`). -/
def pinnedEvolvedProfile (H : PhysicalHeightEvolution) (f : HeightProfile)
    (s t : ℝ) (hst : s ≤ t) : HeightState :=
  spatialCenterPinned 0 (H (f, ⟨(s, t), hst⟩))

end PathLaws.KS

end
