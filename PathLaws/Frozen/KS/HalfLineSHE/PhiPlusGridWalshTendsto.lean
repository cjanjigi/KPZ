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
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineDomain
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineInterior
public import PathLaws.Frozen.KS.HalfLineSHE.KilledWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLinePolymerPartition
public import PathLaws.Frozen.KS.HalfLineSHE.IsPrecutGridField
public import PathLaws.Frozen.KS.HalfLineSHE.WalshTerm
public import PathLaws.Frozen.KS.HalfLineSHE.WalshTermIntegral
public import PathLaws.Frozen.KS.HalfLineSHE.IsGridMildIdentity
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridWalshTendsto

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The grid and killed stochastic terms satisfy the identity in S, `eq:secondmomentintegrals`, and converge in
probability as in `eq:stochtermconverges`, lines 1833–1850 (KS-E41–E43).

Proof outline. Use a common Walsh operator for `eq:phiepsmild`. Linearity, the squared L² isometry and Fubini give
the second-moment identity. The partition and kernel limits, fourth moments and the free heat-square bound give
dominated convergence. The closed Walsh domain supplies the limiting integral. -/
theorem phiPlusGrid_walsh_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : halfLineDomain σ₊ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₊ θ U ∧ IsHalfLineField P W σ₊ U ∧
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      (∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n)) ∧
    ∃ hGrid : ∀ (n : ℕ) (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight (dyadicMesh n) s ⟨t, hst⟩ y x) (positiveOrthant _),
    ∃ J : {J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P //
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J},
      ∀ p : halfLineInterior σ₊,
        let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
        let x : Ioi (0 : ℝ) := ⟨p.1.1.2, by simpa only [mem_Ioi, one_mul] using p.2.2⟩
        let F := fun n => gridWalshIntegrand (dyadicMesh n) (Φ n) t x (hGrid n t x)
        let H := killedWalshIntegrand σ₊ U p
        ∃ X : ∀ n, WalshTerm P W (F n), ∃ Y : WalshTerm P W H,
          (∀ n, IsGridMildIdentity P (dyadicMesh n) θ (Φ n) t x (hGrid n t x) J (X n)) ∧
          (∀ n,
            let f := fun ω => |walshTerm J (X n) ω - walshTerm J Y ω| ^ 2
            let g := fun (q : ℝ × ℝ) ω => |F n (ω, q) - H (ω, q)| ^ 2
            let μ := volume.restrict (Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ))
            Integrable f P ∧ (∀ᵐ q ∂μ, Integrable (g q) P) ∧
              Integrable (fun q => ∫ ω, g q ω ∂P) μ ∧
              (∫ ω, f ω ∂P) = ∫ q, (∫ ω, g q ω ∂P) ∂μ) ∧
          TendstoInMeasure P (fun n => walshTerm J (X n)) atTop (walshTerm J Y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiPlusGrid_walsh_tendsto_provider P W hW Z hZ θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
