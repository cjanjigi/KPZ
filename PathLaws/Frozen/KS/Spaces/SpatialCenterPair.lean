module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

@[expose] public section

namespace PathLaws.KS

/-- Apply the scalar map to the ordered height pair (S, eq. (pidef), lines 768–777). -/
def spatialCenterPair (x : ℝ) (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz :=
  (spatialCenterHeight x p.1, spatialCenterHeight x p.2)

end PathLaws.KS

end
