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
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Proofs.RealizationTransfer.HeightEvolutionLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Provider for `KPZErgodicity.RealizationTransfer.height_tuple_path_law_eq`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.height_tuple_path_law_eq_provider`. -/
theorem height_tuple_path_law_eq_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : SHEModel Ω) (M' : SHEModel Ω') {n : ℕ}
    (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν] :
    heightTuplePathLaw M ν = heightTuplePathLaw M' ν :=
by exact KPZErgodicity.RealizationTransfer.Proofs.height_tuple_path_law_eq_provider M M' ν

end KPZErgodicity.RealizationTransfer

end
