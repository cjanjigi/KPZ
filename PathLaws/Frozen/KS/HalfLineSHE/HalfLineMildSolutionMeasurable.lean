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
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineRawNoiseSigma
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineNoiseSigma
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineTraces
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution

import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionMeasurable

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- A killed-kernel solution in the uniqueness class has an indistinguishable version measurable for its raw
restricted noise, as used in S, `cor:phipmmeasurable`, lines 1714–1722. The original field is measurable after
adjoining the ambient measurable null events.

Proof outline. The Picard convolutions use only earlier noise on the signed quadrant. Take raw-measurable
representatives of the coordinate limits and reconstruct the continuous version from a countable dense set.
Uniqueness gives equality of the processes on a common event. Use ambient coordinate measurability and that event
for the augmented sigma-algebra. -/
theorem halfLineMildSolution_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign)
    (U : halfLineDomain σ → Ω → ℝ) (hU : IsHalfLineContinuousMildSolution P W σ θ U) :
    Measurable[halfLineNoiseSigma P W σ] (fun ω p => U p ω) ∧
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ V ∧ HasHalfLineTraces σ θ V ∧
      Measurable[halfLineRawNoiseSigma W σ] (fun ω p => V p ω) ∧
      (∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.halfLineMildSolution_measurable_provider P W hW θ σ U hU
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
