-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquare
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareCoordinateVector
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareCoordinateIncrementEvent
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingSup
import PathLaws.Provider.KS.UnitSquareChaining.UnitSquareChainingTail

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The unit-square case of `lem:chaining` gives the stretched-exponential tail
in `eq:sIbd` (S, lines 2440–2447 and 2574–2596, KS-E47 and KS-E51).
The output constants depend only on the two constants of the increment bound. -/
theorem unitSquareChaining_tail (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ (a b : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → C(↥(unitSquare a b), ℝ)), Measurable H →
        (∀ (i : Fin 2) (p : ↥(unitSquare a b)) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1),
          ∀ hq : p.val + u • unitSquareCoordinateVector i ∈ unitSquare a b,
            ∀ (m : ℝ) (hm : 0 ≤ m),
              P (unitSquareCoordinateIncrementEvent H i p ⟨u, hu0, hu1⟩ hq ⟨m, hm⟩) ≤
                ENNReal.ofReal (C * Real.exp (-c * m ^ ((3 : ℝ) / 2)))) →
        ∀ m : ℝ, 0 ≤ m →
          P {ω | ENNReal.ofReal m ≤ unitSquareChainingSup (H ω)} ≤
            ENNReal.ofReal (C' * Real.exp (-c' * m ^ ((3 : ℝ) / 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.unitSquareChaining_tail_provider C c hC hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
