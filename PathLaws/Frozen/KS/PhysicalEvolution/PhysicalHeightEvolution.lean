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

/-- The carrier of height evolutions `(f, s, t) ↦ h(t, ·)` with initial height `f`
at time `s`, in Dunlap–Sørensen, `sec:preliminaries` (lines 868–874). -/
abbrev PhysicalHeightEvolution :=
  (↥ckpz × {st : ℝ × ℝ // st.1 ≤ st.2}) → ↥ckpz

end PathLaws.KS

end
