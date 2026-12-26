module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslateTuple
public import PathLaws.Provider.KS.Spaces.SpatialTranslateMem

@[expose] public section

namespace PathLaws.KS

private theorem spatialTranslate_mem (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialTranslate x f.1 ∈ GreensCDRP.ckpz := spatialTranslate_mem_provider x f

/-- S, eq. (taudef): coordinatewise translation preserves the height carrier. -/
theorem spatialTranslateTuple_mem_provider {k : ℕ} (x : ℝ) (f : Fin k → ↥GreensCDRP.ckpz) :
    ∀ i, spatialTranslateTuple x (fun j => (f j).1) i ∈ GreensCDRP.ckpz := by
  intro i
  exact spatialTranslate_mem x (f i)

end PathLaws.KS

end
