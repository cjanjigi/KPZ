module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The closed unit square `T` with lower corner `(a, b)` in the unit-square use
of `lem:chaining` at `eq:sIbd` (S, lines 2437–2447 and 2574–2577). -/
abbrev unitSquare (a b : ℝ) : Set (ℝ × ℝ) := Set.Icc (a, b) (a + 1, b + 1)

end PathLaws

end
