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

import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionUnique

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The uniqueness used before S, `cor:phipmmeasurable`, lines 1714–1722, holds up to indistinguishability on the
quadrant with the corner omitted.

Proof outline. Subtract the two mild identities, cancel their deterministic terms and use uniqueness of the Walsh
integral and its isometry. Apply the iterated inverse-square-root time-kernel estimate to the weighted spatial
supremum of the difference's second moment. Obtain equality at each point and use continuity on a countable dense
set to obtain a common event. -/
theorem halfLineMildSolution_unique {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (θ : ℝ) (σ : HalfLineSign)
    (U V : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineContinuousMildSolution P W σ θ U)
    (hV : IsHalfLineContinuousMildSolution P W σ θ V) :
    ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.halfLineMildSolution_unique_provider P W θ σ U V hU hV
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
