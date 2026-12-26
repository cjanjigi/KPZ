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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Main.Provider.RealizationTransfer.SampledLineAttraction

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The pullback in `1f1s-cv` acts on sampled profiles at one sample, by the line limit `l2p-buslim`. -/
theorem sampled_line_attraction {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N) (hD : is_she_cocycle M N D)
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam ∉ exceptionalSlopes (B ω), ∀ sig : BusemannSign,
      ∀ (f : T → AppendixCExtension.Profile),
        (fun t => positiveProfile (f t)) ∈ sampledInitialDataClass lam T →
        ∃ u : State, IsAttractorClass (B ω) lam sig u ∧
          Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
            (AppendixCExtension.normalize (f t))) (sampledPositiveInfinity T) (𝓝 u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.sampled_line_attraction_provider M B hB N D hD T hT hunbounded
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
