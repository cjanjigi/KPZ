-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingG
import PathLaws.Provider.KS.UnitSquareChaining.UnitSquareChainingGPos

/-! Statement drafts for unit-square chaining in Dunlap–Sørensen. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The function `g` in `eq:sIbd` is positive at positive distances in the unit
interval (S, lines 2447–2454). -/
theorem unitSquareChainingG_pos (z : unitInterval) (hz : 0 < (z : ℝ)) :
    0 < unitSquareChainingG z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.unitSquareChainingG_pos_provider z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
