-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Polymer.GridCoordinates
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Setting.GreenFunction
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.G
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartitionWeight
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartition
public import PathLaws.Frozen.KS.HalfLineGrid.IsTiltedPolymer
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.GridHeatWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridMild

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The grid mild formula in S, `eq:phiepsmild`, corrected by KS-E41.
Its Walsh integrand uses the whole-line pre-cut field and its initial term
uses the positive half-line. At positive endpoints, the left side is the
closed-grid partition `φ_+^ε(t,x)`.

Proof outline: use `phiPlusGrid_eq_cylinder` to identify the pre-cut field
and the closed-grid partition. On the first mesh interval use the free
heat kernel with the positive initial cutoff. Establish full-line restart
from the pre-cut field times the positive cutoff by continuous approximation
and Walsh isometry. Before stochastic Fubini, use free-heat domination and
exponential moments to check joint measurability and the weighted Walsh
norm bound. Induct over the mesh cuts. Compose the deterministic and
pre-cut stochastic kernels at each cut using `GPlusGrid_comp`, then add
the noise integral from that cut to the terminal time. -/
theorem phiPlusGrid_mild {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (ε : Ioi (0 : ℝ)) (θ : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ hGrid : ∀ (t x s y : ℝ) (hst : s < t),
        IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
    ∃ Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ), Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x)) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Φ t x ω = phiPrecutGrid ε (Z ω) θ t x t.2
          (hD t x ω) (hDpos t x ω) ⟨Q t x ω, hQ t x ω⟩) ∧
      ∃ J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P,
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J ∧
        ∀ (t : Ioi (0 : ℝ)) (x : ℝ), 0 < x →
          let f := gridInitialIntegrand ε θ t x t.2 (fun y => hGrid t x 0 y t.2)
          IntegrableOn f (Ioi 0) ∧
          ∃ X : walshDomain P 0 (noiseFiltration P W 0),
            ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
              =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
              gridWalshIntegrand ε Φ t x (hGrid t x) ∧
            ∀ᵐ ω ∂P, ∃ hω : ω ∈ E,
              let e : E := ⟨ω, hω⟩
              phiPlusGrid ε (Z ω) θ t x t.2
                (hD t x e) (hDpos t x e) ⟨Q t x e, hQ t x e⟩ =
                (∫ y in Ioi 0, f y) + (J X : Ω → ℝ) ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiPlusGrid_mild_provider P W hW Z hZ ε θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
