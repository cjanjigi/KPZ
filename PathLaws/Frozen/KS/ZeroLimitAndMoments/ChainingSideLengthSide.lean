-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSideLength
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSide
import PathLaws.Provider.KS.ZeroLimitAndMoments.ChainingSideLengthSide

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- A side of specified positive length in `lem:chaining` has positive intrinsic length,
S 2575–2576. -/
theorem chainingSideLength.side {I : Set ℝ} {b : ℝ} (h : chainingSideLength I b) :
    chainingSide I :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.chainingSideLength.side_provider h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
