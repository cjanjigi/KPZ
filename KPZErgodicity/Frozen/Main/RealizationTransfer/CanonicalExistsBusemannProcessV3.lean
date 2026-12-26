-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import GreensCDRP.Noise.SigmaBasic
public import KPZErgodicity.Main.GreenReconstruction.GreenFactorization
public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannEndpointContinuity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSpatialMonotonicity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannCocycleIdentity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSignedSideLimits
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannGreenRecovery
public import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
public import KPZErgodicity.Main.Busemann.DenseSpatialSideProfiles
public import KPZErgodicity.Main.Shape.CesaroPointConeTransfer
public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannReflectionCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftCovariance
public import KPZErgodicity.Main.Provider.PolymerSpeed.SemiInfinitePolymers
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBrownianMarginal
public import KPZErgodicity.Frozen.Main.RealizationTransfer.BusemannPathProperties
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Main.Provider.RealizationTransfer.CanonicalExistsBusemannProcessV3

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- The joint Brownian and pathwise properties of `main:Bus` hold on the canonical completion. -/
theorem canonical_exists_busemann_process_v3
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle,
      @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T) (completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂completedMeasure P.1, lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign),
        @HasBrownianMarginal HDual (completedSigma P.1) (completedMeasure P.1) B t lam sig) ∧
      ∃ E : Set HDual,
        @MeasurableSet _ (completedSigma P.1) E ∧ completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.canonical_exists_busemann_process_v3_provider D hdense ι P W hW _hrecall Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
