module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import Mathlib.Data.EReal.Inv


@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The source interval `(λ₁ t, λ₂ t)` at positive scaling time in
S `lem:shapefn`, line 1026, with endpoints in the extended reals. -/
def forwardSourceInterval (I : VelocityInterval) (t : Set.Ioi (0 : ℝ)) : Set ℝ :=
  {x : ℝ | I.1.1 * (t.1 : EReal) < (x : EReal) ∧ (x : EReal) < I.1.2 * (t.1 : EReal)}

end PathLaws.KS

end
