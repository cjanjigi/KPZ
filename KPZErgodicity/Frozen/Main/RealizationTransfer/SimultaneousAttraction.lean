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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastGreenField
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsNormalizedSignedProfile
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSampledProfileInvariant
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBasinPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasStrictAttractorSeparation
public import KPZErgodicity.Main.Provider.RealizationTransfer.SimultaneousAttraction

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The signed attractor in `thm:1f1s` uses the physical cocycle of this realization.
The family is measurable for the raw past of Z and precedes the choice of sampling set. -/
theorem simultaneous_attraction {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B) :
    let M := R.sheModel Z hZ
    ∃ (N : AppendixE.WhiteNoiseBase R.probability) (D : SHECocycle N),
      is_she_cocycle M N D ∧ (∀ r ω, N.theta r ω = R.action (.shift r 0) ω) ∧
      ∃ A : Ω → AttractorFamily,
        @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
        ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
          ∃ E : Set Ω,
            MeasurableSet E ∧
            M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
            IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
            A ω lam sig ∈ samplewiseAttractorBasin
              (fun r ω => M.noiseShift r ω) lam T ω ∧
            IsNormalizedSignedProfile (B ω) lam sig ∧
            IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
            (lam ∉ exceptionalSlopes (B ω) →
              HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
            (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.simultaneous_attraction_provider R Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
