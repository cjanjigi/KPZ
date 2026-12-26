module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquare
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareCoordinateVector

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The coordinate increment event for the estimate in `lem:chaining`, with
threshold `m * Real.sqrt u` in the unit-square application
(S, lines 2440–2442 and 2578–2585). -/
def unitSquareCoordinateIncrementEvent {a b : ℝ} {Ω : Type*}
    (H : Ω → C(↥(unitSquare a b), ℝ)) (i : Fin 2) (p : ↥(unitSquare a b))
    (u : ↥(Set.Ioc (0 : ℝ) 1))
    (hq : p.val + (u : ℝ) • unitSquareCoordinateVector i ∈ unitSquare a b)
    (m : ↥(Set.Ici (0 : ℝ))) : Set Ω :=
  {ω | (m : ℝ) * Real.sqrt (u : ℝ) ≤
    |H ω ⟨p.val + (u : ℝ) • unitSquareCoordinateVector i, hq⟩ - H ω p|}

end PathLaws

end
