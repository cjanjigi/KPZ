module

public import PathLaws.Provider.KS.Spaces.GaussianCoordinates
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight
public import PathLaws.Provider.KS.Spaces.Instances

@[expose] public section

namespace PathLaws.KS

open scoped Topology PathLaws.KS.SpaceInstances

/-- S, eq. (pidef) defines πₓ. Joint continuity is a Lean derivation supplied by
`PathLaws.Provider.continuous_ckpz_center` using the topology in S, lines 802–807. -/
theorem spatialCenter_continuous_provider :
    Continuous (Function.uncurry spatialCenterHeight) := by
  -- Apply the joint centering continuity theorem to the two projections.
  exact PathLaws.Provider.continuous_ckpz_center Prod.fst Prod.snd continuous_fst continuous_snd

end PathLaws.KS

end
