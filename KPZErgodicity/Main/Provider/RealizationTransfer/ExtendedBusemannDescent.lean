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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Proofs.RealizationTransfer.Reconstruction

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- As a consequence of reconstruction in `cor:what->w`,
`Proofs.extended_busemann_descent_provider` transports the joint law along a
measure-preserving projection. -/
theorem extended_busemann_descent_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
    (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B')
    (hmZ : Measurable Z') (hmB : Measurable B') :
    B =ᵐ[P] B' ∘ π ∧
      IdentDistrib (fun ω => (Z ω, B ω)) (fun ω => (Z' ω, B' ω)) P P' :=
by exact KPZErgodicity.RealizationTransfer.Proofs.extended_busemann_descent_provider hπ hZ hB hB' hmZ hmB

end KPZErgodicity.RealizationTransfer

end
