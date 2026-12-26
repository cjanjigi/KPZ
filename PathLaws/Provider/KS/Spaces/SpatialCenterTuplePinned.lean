module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple

@[expose] public section

namespace PathLaws.KS


/-- S, eq. (pidef): coordinatewise centering produces pinned heights. -/
theorem spatialCenterTuple_pinned_provider {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) :
    ∀ i : Fin k, (spatialCenterHeightTuple x f i).1 ∈ pinned := by
  intro i
  exact spatialCenter_pinned x (f i)

end PathLaws.KS

end
