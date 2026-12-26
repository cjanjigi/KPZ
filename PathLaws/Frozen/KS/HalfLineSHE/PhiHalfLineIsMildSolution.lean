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
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineDomain
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution

import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIsMildSolution

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The polymer partition field solves the Dirichlet half-line SHE, S `lem:hlSHE` and `eq:hlSHE`–`eq:hlSHE-bc`,
lines 1701–1713 and 1851–1856 (KS-E41–E43).

Proof outline. Pass to the limit in the corrected grid identity at each interior point. Use the moment bound and
Walsh isometry to identify the field with the continuous Picard version with the two traces. Reflect for the
negative side. -/
theorem phiHalfLine_isMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) (σ : HalfLineSign) :
    ∃ U : halfLineDomain σ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ θ U ∧ IsHalfLineContinuousMildSolution P W σ θ U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiHalfLine_isMildSolution_provider P W hW Z hZ θ σ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
