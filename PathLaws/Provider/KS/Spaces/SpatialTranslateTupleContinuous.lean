module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeightTuple
public import PathLaws.Provider.KS.Spaces.GaussianCoordinates

@[expose] public section

namespace PathLaws.KS

open scoped Topology PathLaws.KS.SpaceInstances

/-- S, eq. (taudef) defines translation, and the adjacent tuple convention defines
its coordinatewise action. Lean derives joint tuple continuity by applying
`continuous_ckpz_translate` with the same shift in each coordinate and using the
product topology. The topology underlying scalar continuity is given in S, lines 802–807. -/
theorem spatialTranslateTuple_continuous_provider {k : ℕ} :
    Continuous (Function.uncurry (spatialTranslateHeightTuple (k := k))) := by
  -- Translation is jointly continuous in the spatial shift and the height.
  have hscalar : Continuous (Function.uncurry spatialTranslateHeight) := by
    exact PathLaws.Provider.continuous_ckpz_translate Prod.fst Prod.snd
      continuous_fst continuous_snd
  -- A finite tuple has the product topology, so check each coordinate.
  apply continuous_pi
  intro i
  exact hscalar.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

end PathLaws.KS

end
