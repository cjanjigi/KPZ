module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.UnitInterval

/-! # Unit-interval Sobolev maximum estimates

Draft statements for the Morrey estimate used in the proof of Dunlap–Sørensen
`eq:Sgoesaway`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The supremum `sup_{0 ≤ y ≤ 1} |f(y)|` used for `𝒬_θ` in the proof of
Dunlap–Sørensen `eq:Sgoesaway` (S, line 1523). It is finite for continuous paths. -/
noncomputable def unitIntervalAbsSup (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ y : unitInterval, ENNReal.ofReal |f y|

end PathLaws

end
