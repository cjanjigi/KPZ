module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterMem

@[expose] public section

namespace PathLaws.KS

/-- Centering on the height carrier (S, eq. (pidef), lines 768–777). -/
def spatialCenterHeight (x : ℝ) (f : ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz :=
  ⟨spatialCenter x f.1, spatialCenter_mem x f⟩

end PathLaws.KS

end
