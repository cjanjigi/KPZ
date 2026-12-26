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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastNoise
public import KPZErgodicity.Frozen.Main.RealizationTransfer.FutureNoise
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastBusemann
public import KPZErgodicity.Proofs.RealizationTransfer.Fields

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal

/-- Accepted interface: `KPZErgodicity.RealizationTransfer.Proofs.canonical_past_future_fields_provider`. -/
theorem canonical_past_future_fields_provider (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (B : HDual → SignedCocycle) (T : ℝ) :
    pastBusemann B T = busemannPastSigma B T ∧
    @pastNoise HDual (completedSigma P) (completedMeasure P) W T = originalPastNoise P W T ∧
    @futureNoise HDual (completedSigma P) (completedMeasure P) W T = originalFutureNoise P W T :=
by
  apply KPZErgodicity.RealizationTransfer.Proofs.canonical_past_future_fields_provider

end KPZErgodicity.RealizationTransfer

end
