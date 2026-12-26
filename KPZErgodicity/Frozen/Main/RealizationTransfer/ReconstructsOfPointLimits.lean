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
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Provider.RealizationTransfer.ReconstructsOfPointLimits

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- The dense coordinates of `Bproc2`, their signed limits and `eq:buslimhat`
give the reconstruction event of `cor:what->w` on any extension. -/
theorem reconstructs_of_point_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Set ℝ} (hc : D.Countable) (hd : Dense D)
    (Z : GreensCDRP.NormalizedGreenField Ω) (F : Ω → SignedCocycle)
    (c : Ω → DenseSlopeIndex D → ContinuousCocycle)
    (hs : ∀ᵐ p ∂P, ∀ lam sig q, dense_signed_limit D (c p) lam sig q (F p lam sig q))
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂P,
      F p a.1 .minus = c p a ∧ F p a.1 .plus = c p a)
    (hp : ∀ᵐ p ∂P, ∀ a ∉ extendedExceptionalSlopes (F p),
      ∃ ha : a ∈ equalSignDomain (F p), is_point_busemann_limit (Z p) (F p) ⟨a, ha⟩) :
    Reconstructs D P Z F :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.reconstructs_of_point_limits_provider hc hd Z F c hs hag hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
