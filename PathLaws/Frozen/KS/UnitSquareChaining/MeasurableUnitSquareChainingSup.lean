-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingSup
import PathLaws.Provider.KS.UnitSquareChaining.MeasurableUnitSquareChainingSup

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The distinct-pair supremum in `eq:sIbd` is measurable on the continuous
functions on `T` (S, lines 2444–2447 and 2577, KS-E47). -/
theorem measurable_unitSquareChainingSup {a b : ℝ} :
    Measurable (unitSquareChainingSup (a := a) (b := b)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measurable_unitSquareChainingSup_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
