module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import PathLaws.Frozen.KS.Spaces.SpatialTranslate

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Coordinatewise spatial translation, S, after eq. (pidef). -/
def spatialTranslateTuple {k : ℕ} (x : ℝ) (f : Fin k → ℝ → ℝ) : Fin k → ℝ → ℝ :=
  fun i => spatialTranslate x (f i)

end PathLaws.KS

end
