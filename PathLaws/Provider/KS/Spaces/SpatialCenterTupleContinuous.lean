module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple
import PathLaws.Provider.KS.Spaces.GaussianCoordinates

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- S, eq. (pidef) defines centering and eq. (CKPZ0def) gives its pinned range.
Lean derives joint tuple continuity by applying the scalar continuity lemma
`PathLaws.Provider.continuous_ckpz_center` from GaussianCoordinates coordinatewise. -/
theorem spatialCenterTuple_continuous_provider {k : ℕ} :
    Continuous (Function.uncurry (spatialCenterHeightTuple (k := k))) := by
  rw [show Function.uncurry (spatialCenterHeightTuple (k := k)) =
      fun p i => spatialCenterPinned p.1 (p.2 i) from rfl]
  have hs : Continuous (Function.uncurry spatialCenterPinned) := by
    apply Continuous.subtype_mk
    exact PathLaws.Provider.continuous_ckpz_center Prod.fst Prod.snd continuous_fst continuous_snd
  apply continuous_pi
  intro i
  simpa only [Function.comp_def, Function.uncurry] using
    hs.comp
      (continuous_fst.prodMk ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : ℝ × (Fin k → ↥GreensCDRP.ckpz) → _))))

end PathLaws.KS

end
