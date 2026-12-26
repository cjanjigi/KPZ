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

/-- The coordinate unit vector `e_i` in `lem:chaining`, for dimension two
(S, lines 2440–2442 and 2579–2585). -/
abbrev unitSquareCoordinateVector (i : Fin 2) : ℝ × ℝ :=
  LinearEquiv.finTwoArrow ℝ ℝ (Pi.single i (1 : ℝ))

end PathLaws

end
