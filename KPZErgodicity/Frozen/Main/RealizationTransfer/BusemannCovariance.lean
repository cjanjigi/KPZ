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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Main.Provider.RealizationTransfer.BusemannCovariance

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- In `thm:bcov` each fixed shift or shear and the space reflection have a full
event on which all signed coordinates obey the covariance identity. -/
theorem busemann_covariance {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) (B : Ω → SignedCocycle)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hB : ∃ D, Reconstructs D A.probability Z B) :
    (∀ r z : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShift r z (B (A.action (.shift (-r) (-z)) ω)) = B ω) ∧
    (∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleReflection (B (A.action .spaceReflection ω)) = B ω) ∧
    ∀ r c : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShear r c (B (A.action (.shear r c) ω)) = B ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.busemann_covariance_provider A B Z hZ hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
