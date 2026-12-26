module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import Mathlib.Data.EReal.Inv


@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The exterior velocity region in KS-E12 for S `lem:shapefn`, lines 1021–1028. -/
def forwardExteriorRegion (t : Set.Ioi (0 : ℝ)) (A : Set.Ici (0 : ℝ)) : Set ℝ :=
  {x : ℝ | A.1 * t.1 < |x|}

end PathLaws.KS

end
