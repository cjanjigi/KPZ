module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Provider.KS.Spaces.GaussianCoordinates
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- S, eq. (pidef) defines centering and lines 812–818 identify its pinned range.
The Lean proof obtains joint continuity from `continuous_ckpz_center` and passes
to the pinned codomain using its subtype topology. -/
theorem spatialCenter_pinned_continuous_provider :
    Continuous (Function.uncurry spatialCenterPinned) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : ℝ × ↥GreensCDRP.ckpz => spatialCenterHeight p.1 p.2)
  exact PathLaws.Provider.continuous_ckpz_center Prod.fst Prod.snd continuous_fst continuous_snd

end PathLaws.KS

end
