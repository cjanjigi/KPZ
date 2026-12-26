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

import PathLaws.Provider.KS.HalfLineSHE.EqOfIsTiltedPolymer

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The ordered cylinders and terminal pin in S, `eq:Qdef`, lines 1628–1636
(KS-E38), determine the tilted law and hence the partition in `eq:phidef`. -/
theorem eq_of_isTiltedPolymer (z : NormalizedGreenFunction) (θ : ℝ)
    (t : Ioi (0 : ℝ)) (x : ℝ) (hD : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hDpos : 0 < tiltedPartition z θ t x t.2 hD)
    (Q R : PathLaw 0 t) (hQ : IsTiltedPolymer z θ t x t.2 hD hDpos Q)
    (hR : IsTiltedPolymer z θ t x t.2 hD hDpos R) : Q = R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.eq_of_isTiltedPolymer_provider z θ t x hD hDpos Q R hQ hR
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
