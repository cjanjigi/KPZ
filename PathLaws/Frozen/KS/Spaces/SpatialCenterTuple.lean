module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import PathLaws.Frozen.KS.Spaces.SpatialCenter

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Coordinatewise horizontal centering, S, after eq. (pidef). -/
def spatialCenterTuple {k : ℕ} (x : ℝ) (f : Fin k → ℝ → ℝ) : Fin k → ℝ → ℝ :=
  fun i => spatialCenter x (f i)

end PathLaws.KS

end
