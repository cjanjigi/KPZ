module

public import PathLaws.Provider.KS.Spaces.GaussianCoordinates
public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeight

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- S, eq. (taudef) defines τ_c; S, lines 802–807 give the topology and log
    homeomorphism. Joint continuity follows from the Lean derivation
    `PathLaws.Provider.continuous_ckpz_translate`. -/
theorem spatialTranslate_continuous_provider :
    Continuous (Function.uncurry spatialTranslateHeight) := by
  -- Apply the joint translation theorem to the two coordinate projections.
  exact PathLaws.Provider.continuous_ckpz_translate Prod.fst Prod.snd continuous_fst continuous_snd

end PathLaws.KS
end
