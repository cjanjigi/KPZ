module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Spatial translation τₓ, S, eq. (taudef). -/
def spatialTranslate (x : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y => f (x + y)

end PathLaws.KS

end
