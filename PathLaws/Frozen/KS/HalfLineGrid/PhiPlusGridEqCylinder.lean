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
public import PathLaws.Frozen.KS.HalfLineGrid.GridGreenWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant
public import PathLaws.Frozen.KS.HalfLineGrid.GridCylinderIntegral
import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridEqCylinder

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The grid partition cylinder formula in S, `eq:phiepsdef`.
KS-E41 uses the same cylinder integral for the pre-cut field at every endpoint.

Proof outline: use the common law from `tiltedPolymer_qdef`. Restrict its
initial and strictly interior coordinates to the positive orthant and cancel
its normalizing partition. At a positive terminal endpoint, the closed-grid
event adds a satisfied test. -/
theorem phiPlusGrid_eq_cylinder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
          ∃ hQ : IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω),
            ∀ (ε : Ioi (0 : ℝ)),
              ∃ hΦ : IntegrableOn (gridGreenWeight ε (Z ω) θ t x ht) (positiveOrthant _),
                phiPrecutGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ ∧
                (0 < x → phiPlusGrid ε (Z ω) θ t x ht hD hDpos ⟨Q θ t ht x ω, hQ⟩ =
                  gridCylinderIntegral ε (Z ω) θ t x ht hΦ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiPlusGrid_eq_cylinder_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
