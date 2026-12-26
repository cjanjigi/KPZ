module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PathLaws.KS

/-- The interval integral in `lem:R1moments`, S lines 2602–2605 and 2608–2610.
The carrier records integrability of the integrand on the entire interval. -/
noncomputable def brownianIntervalIntegral (lambda : Ioi (0 : ℝ)) (f : C(ℝ, ℝ)) :
    {I : ℝ // IntegrableOn (fun y => Real.exp (f y + (lambda : ℝ) * y)) (Icc (-1) 0)} :=
  ⟨∫ y in Icc (-1) 0, Real.exp (f y + (lambda : ℝ) * y),
    by
      have hContinuous : Continuous (fun y => Real.exp (f y + (lambda : ℝ) * y)) :=
        Real.continuous_exp.comp (f.continuous.add (continuous_const.mul continuous_id))
      exact hContinuous.continuousOn.integrableOn_compact isCompact_Icc⟩

end PathLaws.KS

end
