module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Horizontal centering πₓ, S, eq. (pidef). -/
def spatialCenter (x : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y => f (x + y) - f x

end PathLaws.KS

end
