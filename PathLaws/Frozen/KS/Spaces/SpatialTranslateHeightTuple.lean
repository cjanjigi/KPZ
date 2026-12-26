module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeight

@[expose] public section

namespace PathLaws.KS

/-- Coordinatewise translation of height tuples (S, eq. (taudef), lines 768–777). -/
def spatialTranslateHeightTuple {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) : Fin k → ↥GreensCDRP.ckpz :=
  fun i => spatialTranslateHeight x (f i)

end PathLaws.KS

end
