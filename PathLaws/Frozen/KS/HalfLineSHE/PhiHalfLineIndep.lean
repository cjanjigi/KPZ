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
public import PathLaws.Frozen.KS.HalfLineSHE.IsCommonHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

import PathLaws.Provider.KS.HalfLineSHE.PhiHalfLineIndep

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The two processes of S, `cor:phipmmeasurable`, lines 1717–1723 (KS-E43), have raw-local mild versions that
realize `eq:phidef` together on one conull set.

Proof outline. Establish continuity of the quenched readout and extend dense-set equality with the mild version.
Apply mild uniqueness and raw locality, then use the null overlap of the two noises' supports. -/
theorem phiHalfLine_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : (σ : HalfLineSign) → halfLineDomain σ → Ω → ℝ,
      (∀ σ, IsHalfLineContinuousMildSolution P W σ θ (U σ) ∧
        Measurable[halfLineRawNoiseSigma W σ] (fun ω p => U σ p ω)) ∧
      (∀ σ V, IsHalfLineContinuousMildSolution P W σ θ V →
        ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U σ p ω = V p ω) ∧
      IndepFun (fun ω p => U σ₊ p ω) (fun ω p => U σ₋ p ω) P ∧
      IsCommonHalfLinePolymerPartition P Z θ U :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiHalfLine_indep_provider P W hW Z hZ θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
