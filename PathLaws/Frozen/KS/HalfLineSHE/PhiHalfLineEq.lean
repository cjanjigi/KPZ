-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.NegativeSurvival
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineSign
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer

import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineEq

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The value of `φ_±` in S, `eq:phidef`, lines 1702–1705, is independent of the law certificate for `eq:Qdef`. -/
theorem phiHalfLine_eq (σ : HalfLineSign) (z : NormalizedGreenFunction) (θ : ℝ)
    (t : Ioi (0 : ℝ)) (x : ℝ) (hD : Integrable (tiltedPartitionWeight z (σ.1 * θ) t x t.2))
    (hDpos : 0 < tiltedPartition z (σ.1 * θ) t x t.2 hD)
    (Q R : {Q : PathLaw 0 t // IsTiltedPolymer z (σ.1 * θ) t x t.2 hD hDpos Q}) :
    phiHalfLine σ z θ t x hD hDpos Q = phiHalfLine σ z θ t x hD hDpos R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiHalfLine_eq_provider σ z θ t x hD hDpos Q R
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
