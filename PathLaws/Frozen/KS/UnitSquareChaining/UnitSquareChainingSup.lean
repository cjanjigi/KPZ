module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquare
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingG

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The extended nonnegative supremum of increment ratios in `eq:sIbd`
(S, lines 2444–2447, KS-E47). The two points are distinct. -/
noncomputable def unitSquareChainingSup {a b : ℝ} (H : C(↥(unitSquare a b), ℝ)) : ℝ≥0∞ :=
  ⨆ (p : ↥(unitSquare a b)) (q : ↥(unitSquare a b)) (_ : p ≠ q),
    -- Each coordinate distance is bounded by the length of its interval.
    let dx : unitInterval := ⟨|q.val.1 - p.val.1|, abs_nonneg _, by
      simpa only [Real.dist_eq, add_sub_cancel_left] using
        Real.dist_le_of_mem_Icc (x' := a) (y' := a + 1)
          ⟨q.property.1.1, q.property.2.1⟩ ⟨p.property.1.1, p.property.2.1⟩⟩
    let dy : unitInterval := ⟨|q.val.2 - p.val.2|, abs_nonneg _, by
      simpa only [Real.dist_eq, add_sub_cancel_left] using
        Real.dist_le_of_mem_Icc (x' := b) (y' := b + 1)
          ⟨q.property.1.2, q.property.2.2⟩ ⟨p.property.1.2, p.property.2.2⟩⟩
    ENNReal.ofReal (|H q - H p| / (unitSquareChainingG dx + unitSquareChainingG dy))

end PathLaws

end
