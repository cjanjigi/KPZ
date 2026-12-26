module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingSup

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The distinct-pair supremum in `eq:sIbd` is measurable on the continuous
functions on `T` (KS-E47). -/
theorem measurable_unitSquareChainingSup_provider {a b : ℝ} :
    Measurable (unitSquareChainingSup (a := a) (b := b)) := by
  -- A supremum of continuous ratio terms is lower semicontinuous.
  apply LowerSemicontinuous.measurable
  unfold unitSquareChainingSup
  apply lowerSemicontinuous_iSup
  intro p
  apply lowerSemicontinuous_iSup
  intro q
  apply lowerSemicontinuous_iSup
  intro h
  -- For fixed points, evaluation and the ratio are continuous in the function.
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  fun_prop

end PathLaws
end
