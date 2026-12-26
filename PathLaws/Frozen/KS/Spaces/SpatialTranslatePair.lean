module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeight

@[expose] public section

namespace PathLaws.KS

/-- Apply the scalar map to the ordered height pair (S, eq. (taudef), lines 768–777). -/
def spatialTranslatePair (x : ℝ) (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz :=
  (spatialTranslateHeight x p.1, spatialTranslateHeight x p.2)

end PathLaws.KS

end
