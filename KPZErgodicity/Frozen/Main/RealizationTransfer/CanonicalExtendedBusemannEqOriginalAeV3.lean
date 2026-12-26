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
public import KPZErgodicity.Main.Provider.RealizationTransfer.CanonicalExtendedBusemannEqOriginalAeV3

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- The completed descent of `cor:what->w` identifies the extension with the original field. -/
theorem canonical_extended_busemann_eq_original_ae_v3
    (D : Set ℝ) (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (B : HDual → SignedCocycle)
    (hB : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B)
    (ν : Measure (ExtendedSpace HDual D)) [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (completedSigma P)
      extendedBase (extendedProbability ν) (completedMeasure P))
    (F : ExtendedSpace HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.canonical_extended_busemann_eq_original_ae_v3_provider D P W Z B hB ν hbase F hF hag hpoint
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
