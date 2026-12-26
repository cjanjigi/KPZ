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
import PathLaws.Provider.KS.HalfLineGrid.TiltedPolymerQdef

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The endpoint-pinned law `Q_{θ,t,x}` and its density in S, `eq:Qdef`,
corrected by KS-E38. The starting coordinate can be observed
or integrated out. The last path coordinate is fixed at `x`.

Proof outline: use a Gaussian bound for the exponential-density measure
and `Provider.dirac_endpoints_mem_icmm` for the endpoint pair. Specialize
`existsUnique_m2mPolymer_with_finiteDimLaw_ae_provider` on its common event,
using the point-to-point family from `existsUnique_p2pPolymer_ae_provider`.
Evaluate the terminal Dirac factor, and integrate out the initial coordinate
for the interior law. With the terminal pin, sorted cylinders determine the
path law by `PathLaws.eq_of_finset_eval_map_eq_on_dense`. Choose the characterized law on a
measurable conull subset of the common event and use the parameter-dependent
cylinder integrals and `measurable_path_law_of_sorted_grids` for measurability
in the environment. -/
theorem tiltedPolymer_qdef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
            IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω) ∧
            ∀ R : PathLaw 0 t, IsTiltedPolymer (Z ω) θ t x ht hD hDpos R →
              R = Q θ t ht x ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.tiltedPolymer_qdef_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
