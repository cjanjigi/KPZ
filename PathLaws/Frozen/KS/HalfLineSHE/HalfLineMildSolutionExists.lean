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
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution

import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExists

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The killed-kernel solution exists in the class used in the well-posedness argument preceding S,
`cor:phipmmeasurable`, lines 1714–1722.

Proof outline. Iterate the Walsh convolution from the initial term. The weighted square kernel is bounded after
spatial integration by a constant times the inverse square root of the time gap. Use this for Picard convergence and
the heat-kernel increments for continuity with the two traces. -/
theorem halfLineMildSolution_exists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign) :
    ∃ U : halfLineDomain σ → Ω → ℝ, IsHalfLineContinuousMildSolution P W σ θ U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.halfLineMildSolution_exists_provider P W hW θ σ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
