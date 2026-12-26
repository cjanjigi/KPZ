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
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridFourthMomentLe

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The uniform fourth-moment domination in the proof of S, `eq:stochtermconverges`, lines 1838–1844 (KS-E43). Use
the pre-cut grid field on the whole line as required by KS-E41.

Proof outline. Use the annealed identity's conull realization. Both survival probabilities are at most one. Bound
the full partition using bounded-duration Green kernel moments, Minkowski’s inequality and the free heat
convolution. -/
theorem phiPlusGrid_fourthMoment_le (t θ : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
      (hZ : IsNormalizedGreenField P W Z) (s y : ℝ) (hs : 0 < s), s ≤ t →
      ∃ Q : TiltedPolymerFamily P W hW Z hZ (σ₊.1 * θ) ⟨s, hs⟩ y,
        let P_E := P.comap (Subtype.val : Q.E → Ω)
        let f := fun n (ω : Q.E) =>
          |phiPrecutGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) s y hs
            (Q.hD ω) (Q.hDpos ω) ⟨Q.Q ω, Q.hQ ω⟩| ^ 4
        let g := fun ω : Q.E =>
          |phiHalfLine σ₊ (Z ω) θ ⟨s, hs⟩ y (Q.hD ω) (Q.hDpos ω) ⟨Q.Q ω, Q.hQ ω⟩| ^ 4
        Integrable g P_E ∧
        ∀ n, Integrable (f n) P_E ∧
          max (∫ ω, f n ω ∂P_E) (∫ ω, g ω ∂P_E) ≤ C * Real.exp (4 * θ * y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiPlusGrid_fourthMoment_le_provider t θ ht
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
