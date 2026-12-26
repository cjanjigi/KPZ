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

/-- The function `g` on the closed unit interval in the denominator of `eq:sIbd`
(S, lines 2447–2454). -/
noncomputable def unitSquareChainingG (z : unitInterval) : ℝ :=
  if (z : ℝ) = 0 then 0 else Real.sqrt (z : ℝ) * Real.log (2 / (z : ℝ)) ^ ((2 : ℝ) / 3)

end PathLaws

end
