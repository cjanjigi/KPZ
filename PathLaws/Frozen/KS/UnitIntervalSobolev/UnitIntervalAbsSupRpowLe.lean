-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.UnitInterval
public import PathLaws.Frozen.KS.UnitIntervalSobolev.UnitIntervalAbsSup
import PathLaws.Provider.KS.UnitIntervalSobolev.UnitIntervalAbsSupRpowLe

/-! # Unit-interval Sobolev maximum estimates

Draft statements for the Morrey estimate used in the proof of Dunlap–Sørensen
`eq:Sgoesaway`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The deterministic unit-interval bound underlying the Morrey estimate in the proof of
Dunlap–Sørensen `eq:Sgoesaway` (S, lines 1520–1523), with the factor from KS-MAP-2 §3. -/
theorem unitInterval_absSup_rpow_le (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f unitInterval) :
    unitIntervalAbsSup f ≠ ⊤ ∧
      IntegrableOn (fun y => |f y| ^ p) unitInterval ∧
      IntegrableOn (fun y => |derivWithin f unitInterval y| ^ p) unitInterval ∧
      (unitIntervalAbsSup f).toReal ^ p ≤ (2 : ℝ) ^ (p - 1) *
        ((∫ y in unitInterval, |f y| ^ p) +
          (∫ y in unitInterval, |derivWithin f unitInterval y| ^ p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.unitInterval_absSup_rpow_le_provider p hp f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
