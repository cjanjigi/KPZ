module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSideLength
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSide

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- A side of specified positive length in `lem:chaining` has positive intrinsic length,
S 2575–2576. -/
theorem chainingSideLength.side_provider {I : Set ℝ} {b : ℝ} (h : chainingSideLength I b) :
    chainingSide I := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 ▸ h.2.2.2.2⟩

end PathLaws.KS

end
