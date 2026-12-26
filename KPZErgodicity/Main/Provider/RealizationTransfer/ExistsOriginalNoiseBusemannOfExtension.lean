module

public import KPZErgodicity.Proofs.RealizationTransfer.OriginalBusemannCoreWired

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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Provider for `KPZErgodicity.RealizationTransfer.exists_original_noise_busemann_of_extension`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.exists_original_noise_busemann_of_extension_provider`. -/
theorem exists_original_noise_busemann_of_extension_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    {ν : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π ν P)
    {Z' : GreensCDRP.NormalizedGreenField Ω'} (hz : Z' =ᵐ[ν] Z ∘ π)
    (F : Ω' → SignedCocycle) (hF : Reconstructs D ν Z' F) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧
      F =ᵐ[ν] B ∘ π ∧
      IdentDistrib (fun p => (Z' p, F p)) (fun ω => (Z ω, B ω)) ν P :=
by apply KPZErgodicity.RealizationTransfer.Proofs.exists_original_noise_busemann_of_extension_provider <;> assumption

end KPZErgodicity.RealizationTransfer

end
