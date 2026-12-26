module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingG

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/- The implicit positivity calculation in eq:sIbd, using the definition of
g in lines 2447–2454 of `kpz-shocks.tex`. -/
theorem unitSquareChainingG_pos_provider (z : unitInterval) (hz : 0 < (z : ℝ)) :
    0 < unitSquareChainingG z := by
  have hz1 : (z : ℝ) ≤ 1 := z.property.2
  have hzne : (z : ℝ) ≠ 0 := ne_of_gt hz
  have h_one_lt_two_div : (1 : ℝ) < 2 / (z : ℝ) := by
    rw [lt_div_iff₀ hz]
    nlinarith
  have hlogtwo : 0 < Real.log (2 / (z : ℝ)) := Real.log_pos h_one_lt_two_div
  simp [unitSquareChainingG, hz, hzne]; positivity

end PathLaws

end
