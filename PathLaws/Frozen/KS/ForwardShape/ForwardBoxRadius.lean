module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import Mathlib.Data.EReal.Inv


@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The box radius `n` in KS-E12 for S `lem:shapefn`, lines 1021–1028. -/
noncomputable def forwardBoxRadius (C : Set.Ici (0 : ℝ)) (t : Set.Ioi C.1) (x : ℝ) : ℕ :=
  ⌈t.1 + 2 * C.1 + |x| + 1⌉₊

end PathLaws.KS

end
