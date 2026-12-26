module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslateMem

@[expose] public section

namespace PathLaws.KS

/-- Translation on the height carrier (S, eq. (taudef), lines 768–777). -/
def spatialTranslateHeight (x : ℝ) (f : ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz :=
  ⟨spatialTranslate x f.1, spatialTranslate_mem x f⟩

end PathLaws.KS

end
