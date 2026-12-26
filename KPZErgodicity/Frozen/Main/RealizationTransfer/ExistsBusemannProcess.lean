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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastNoise
public import KPZErgodicity.Frozen.Main.RealizationTransfer.FutureNoise
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBrownianMarginal
public import KPZErgodicity.Frozen.Main.RealizationTransfer.BusemannPathProperties
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastBusemann
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Main.Provider.RealizationTransfer.ExistsBusemannProcess

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- The original signed process has the Brownian marginals and path properties of `main:Bus`. -/
theorem exists_busemann_process {Ω : Type*} [MeasurableSpace Ω] (D : Set ℝ) (hcount : D.Countable) (hdense : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧
      (∀ T : ℝ, pastBusemann B T ≤ pastNoise P W T ∧
        Indep (pastBusemann B T) (futureNoise P W T) P) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂P,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign), HasBrownianMarginal P B t lam sig) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.exists_busemann_process_provider D hcount hdense P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
