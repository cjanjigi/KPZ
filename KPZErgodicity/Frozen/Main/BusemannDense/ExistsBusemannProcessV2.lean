-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.Busemann.OriginalPastNoise
public import KPZErgodicity.Frozen.Main.Busemann.OriginalFutureNoise
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastSigma
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannEndpointContinuity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSpatialMonotonicity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannCocycleIdentity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSignedSideLimits
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannGreenRecovery
public import KPZErgodicity.Main.Provider.BusemannDense.R8.ExistsBusemannProcessV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The process of `main:Bus` with the Green reconstruction of `cor:what->w` over the slope set of `Omhat2`. -/
theorem exists_busemann_process_v2
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann_v2 D P.1 W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign) (BM : Measure C(ℝ, ℝ)),
        PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
        @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
          (fun ω => signedSpatialIncrements (B ω) lam sig t)
          (fun f => brownianSpatialIncrements f lam)
          (HermiteSobolev.completedMeasure P.1) BM) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        busemann_endpoint_continuity (B ω) ∧
        busemann_spatial_monotonicity (B ω) ∧
        busemann_cocycle_identity (B ω) ∧
        busemann_signed_side_limits (B ω) ∧
        busemann_green_recovery (Z ω) (B ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_busemann_process_v2_provider D hdense ι P W hW hrecall Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
