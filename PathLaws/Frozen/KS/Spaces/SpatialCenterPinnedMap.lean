module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinned
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff

@[expose] public section

namespace PathLaws.KS

/-- Centering with pinned codomain (S, eq. (pidef), lines 768–777). -/
def spatialCenterPinned (x : ℝ) (f : ↥GreensCDRP.ckpz) : KPZErgodicity.HeightState :=
  ⟨spatialCenterHeight x f, (mem_pinned_iff _).mp (spatialCenter_pinned x f)⟩

end PathLaws.KS

end
