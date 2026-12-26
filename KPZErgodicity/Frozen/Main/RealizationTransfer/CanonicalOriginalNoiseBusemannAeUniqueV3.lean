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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Main.Provider.RealizationTransfer.CanonicalOriginalNoiseBusemannAeUniqueV3

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- For any fixed dense set the uniqueness in `cor:what->w` specializes to
the original field on the canonical completion. -/
theorem canonical_original_noise_busemann_ae_unique_v3 (D : Set ℝ)
    (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual) (B₁ B₂ : HDual → SignedCocycle)
    (h₁ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B₁)
    (h₂ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B₂) :
    ∀ᵐ ω ∂completedMeasure P, B₁ ω = B₂ ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.canonical_original_noise_busemann_ae_unique_v3_provider D P W Z B₁ B₂ h₁ h₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
