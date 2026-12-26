module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import Mathlib.Data.EReal.Inv

public import PathLaws.Frozen.KS.ForwardShape.ForwardSourceInterval

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The compact velocity restriction in KS-E12 for S `lem:shapefn`, lines 1021–1028. -/
def forwardCompactRegion (I : VelocityInterval) (t : Set.Ioi (0 : ℝ))
    (A : Set.Ici (0 : ℝ)) : Set ℝ :=
  forwardSourceInterval I t ∩ Set.Icc (-(A.1 * t.1)) (A.1 * t.1)

end PathLaws.KS

end
