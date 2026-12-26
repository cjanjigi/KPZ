module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight
public import PathLaws.Provider.KS.Spaces.MemPinnedIff

@[expose] public section

namespace PathLaws.KS

private theorem mem_pinned_iff (f : ↥GreensCDRP.ckpz) : f ∈ pinned ↔ f.1 0 = 0 :=
  mem_pinned_iff_provider f

/-- S, eq. (pidef) and eq. (CKPZ0def): evaluate the centered path at zero. -/
theorem spatialCenter_pinned_provider (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialCenterHeight x f ∈ pinned := by
  simp [mem_pinned_iff, spatialCenterHeight, spatialCenter]

end PathLaws.KS

end
