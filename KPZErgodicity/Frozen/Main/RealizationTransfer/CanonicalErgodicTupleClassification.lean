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
public import KPZErgodicity.Main.Provider.HeightTuple.ErgodicHeightTupleClassification
public import KPZErgodicity.Main.Provider.HeightTuple.BusemannHeightTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimit
public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleExistsAeUnique
public import KPZErgodicity.Frozen.Main.Synchronization.SamplewiseAttractorBasin
public import KPZErgodicity.Frozen.Main.Synchronization.SampledPositiveInfinity
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.Synchronization.PastGreenSigma
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamilySigma
public import KPZErgodicity.Frozen.Main.Synchronization.StateHasSlopeGrowth
public import KPZErgodicity.Frozen.Main.Synchronization.IsPositiveTimeBorelSheState
public import KPZErgodicity.Frozen.Main.Synchronization.PositiveSampledInfinity
public import KPZErgodicity.Frozen.Main.Synchronization.BorelSlopeClass
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Main.Provider.RealizationTransfer.CanonicalErgodicTupleClassification

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- `thm:inv-n.ii` specializes to the joint Radon-class classification on canonical noise. -/
theorem canonical_ergodic_tuple_classification
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      IsSols (Ω := NullMeasurableSpace HDual P.1) Z S ∧
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannTupleClassLaw P.1 B am 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.canonical_ergodic_tuple_classification_provider ι P W hW hrecall Z hZ B hB n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
