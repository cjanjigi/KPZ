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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalV3Core

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- Provider for `KPZErgodicity.RealizationTransfer.canonical_exists_original_noise_busemann_v3`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.canonical_exists_original_noise_busemann_v3_provider`. -/
theorem canonical_exists_original_noise_busemann_v3_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle,
      @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W Z B :=
by exact KPZErgodicity.RealizationTransfer.Proofs.canonical_exists_original_noise_busemann_v3_provider D hdense ι P W hW _hrecall Z hZ

end KPZErgodicity.RealizationTransfer

end
