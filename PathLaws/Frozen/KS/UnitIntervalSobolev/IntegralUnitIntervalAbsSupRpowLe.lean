-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.UnitInterval
public import PathLaws.Frozen.KS.UnitIntervalSobolev.UnitIntervalAbsSup
import PathLaws.Provider.KS.UnitIntervalSobolev.IntegralUnitIntervalAbsSupRpowLe

/-! # Unit-interval Sobolev maximum estimates

Draft statements for the Morrey estimate used in the proof of Dunlap–Sørensen
`eq:Sgoesaway`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The expected unit-interval maximum estimate in the proof of Dunlap–Sørensen
`eq:Sgoesaway` (S, lines 1520–1525). The constant depends only on `p`, and the two
integrated moments are assumed finite on the product with unit-interval Lebesgue measure. -/
theorem integral_unitInterval_absSup_rpow_le (p : ℝ) (hp : 1 < p) :
    ∃ Cₚ : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Ω → ℝ → ℝ),
      (∀ᵐ ω ∂P, ContDiffOn ℝ 1 (f ω) unitInterval) →
      Measurable (fun z : Ω × unitInterval => f z.1 z.2) →
      Measurable (fun z : Ω × unitInterval => derivWithin (f z.1) unitInterval z.2) →
      Integrable (fun z : Ω × ℝ => |f z.1 z.2| ^ p)
        (P.prod (volume.restrict unitInterval)) →
      Integrable (fun z : Ω × ℝ => |derivWithin (f z.1) unitInterval z.2| ^ p)
        (P.prod (volume.restrict unitInterval)) →
      (∀ᵐ ω ∂P, unitIntervalAbsSup (f ω) ≠ ⊤) ∧
      (∀ᵐ y ∂(volume.restrict unitInterval),
        Integrable (fun ω => |f ω y| ^ p) P ∧
        Integrable (fun ω => |derivWithin (f ω) unitInterval y| ^ p) P) ∧
      IntegrableOn (fun y => ∫ ω, |f ω y| ^ p ∂P) unitInterval ∧
      IntegrableOn (fun y => ∫ ω, |derivWithin (f ω) unitInterval y| ^ p ∂P) unitInterval ∧
      Integrable (fun ω => (unitIntervalAbsSup (f ω)).toReal ^ p) P ∧
      (∫ ω, (unitIntervalAbsSup (f ω)).toReal ^ p ∂P) ≤ Cₚ *
        ((∫ y in unitInterval, ∫ ω, |f ω y| ^ p ∂P) +
          (∫ y in unitInterval, ∫ ω, |derivWithin (f ω) unitInterval y| ^ p ∂P)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by
  exact PathLaws.integral_unitInterval_absSup_rpow_le_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
