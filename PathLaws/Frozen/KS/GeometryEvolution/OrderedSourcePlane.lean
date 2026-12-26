module

public import GreensCDRP.Frozen.Assumptions.CKPZ

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- The ordered source plane in `eq:hmonotone-prep`. -/
def orderedSourcePlane : Set (ℝ × ℝ) := {y | y.1 < y.2}

end GeometryEvolution

end PathLaws.KS

end
