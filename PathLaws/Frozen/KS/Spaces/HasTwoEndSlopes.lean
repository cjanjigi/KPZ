module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- S, eq. (Ythetadef): the two end limits defining asymptotic slope. -/
def hasTwoEndSlopes (a : ℝ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun y : ℝ => f y / y) atBot (nhds a) ∧
  Tendsto (fun y : ℝ => f y / y) atTop (nhds a)

end PathLaws.KS

end
