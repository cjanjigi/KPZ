-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingG
import PathLaws.Provider.KS.UnitSquareChaining.ContinuousUnitSquareChainingG

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The function `g` in `eq:sIbd` is continuous on the closed unit interval
(S, lines 2447–2454). -/
theorem continuous_unitSquareChainingG : Continuous unitSquareChainingG :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.continuous_unitSquareChainingG_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
