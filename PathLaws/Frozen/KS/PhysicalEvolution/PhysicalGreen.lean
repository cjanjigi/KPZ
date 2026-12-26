module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability


@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- The SHE kernel `Z(t, x | s, y)` in Dunlap–Sørensen, `eq:SHE` as used in
`sec:preliminaries` (lines 859–867), is the unnormalized Green function at inverse
temperature one on strictly ordered times. -/
noncomputable abbrev physicalGreen (z : NormalizedGreenFunction) (t x s y : ℝ)
    (hst : s < t) : ℝ :=
  greenFunction z 1 s y t x hst

end PathLaws.KS

end
