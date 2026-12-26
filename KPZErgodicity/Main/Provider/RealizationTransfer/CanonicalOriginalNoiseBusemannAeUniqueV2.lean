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
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalDense

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- As a consequence of reconstruction in `cor:what->w`, the accepted R3
`OriginalNoiseBusemannAeUniqueV2` provider identifies the common dense ratios
and one-sided limits, giving canonical v2 uniqueness. -/
theorem canonical_original_noise_busemann_ae_unique_v2_provider (D : Set ℝ)
    (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual) (B₁ B₂ : HDual → SignedCocycle)
    (h₁ : is_original_noise_busemann_v2 D P W Z B₁)
    (h₂ : is_original_noise_busemann_v2 D P W Z B₂) :
    ∀ᵐ ω ∂completedMeasure P, B₁ ω = B₂ ω :=
by exact KPZErgodicity.RealizationTransfer.Proofs.canonical_original_noise_busemann_ae_unique_v2_provider D P W Z B₁ B₂ h₁ h₂

end KPZErgodicity.RealizationTransfer

end
