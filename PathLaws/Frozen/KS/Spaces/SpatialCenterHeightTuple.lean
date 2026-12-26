module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap

@[expose] public section

namespace PathLaws.KS

/-- Coordinatewise centering of height tuples (S, eq. (pidef), lines 768–777). -/
def spatialCenterHeightTuple {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) : Fin k → KPZErgodicity.HeightState :=
  fun i => spatialCenterPinned x (f i)

end PathLaws.KS

end
