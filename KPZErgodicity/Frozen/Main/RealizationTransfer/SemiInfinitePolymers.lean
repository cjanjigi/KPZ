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
public import KPZErgodicity.Main.Provider.RealizationTransfer.SemiInfinitePolymers

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- The laws Q of `pi` form one family on the common event of `lm:sem-pol`.
The characterization singles out each law before its regularity, limits and speed. -/
theorem semi_infinite_polymers {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧ ∀ ω ∈ E,
    ∃ Q : ℝ → BusemannSign → (t : ℝ) → ℝ → BackwardPolymerLaw t,
      (∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        is_backward_polymer (Z ω) (B ω) lam sig t y (Q lam sig t y) ∧
        (∀ R, is_backward_polymer (Z ω) (B ω) lam sig t y R → R = Q lam sig t y) ∧
        ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
          ∀ᵐ X ∂(Q lam sig t y).toMeasure, backward_path_locally_holder t α X) ∧
      (∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign),
              point_polymer_window_limit (Z ω) s t y hst p (Q lam sig t y) ∧
              line_polymer_window_limit (Z ω) s t y hst f (Q lam sig t y)) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign),
        (Q lam sig t y).toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign), backward_polymer_root_limit t y (Q lam sig t)) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        signed_polymer_window_limit (Z ω) (B ω) s t y lam side (Q lam side t y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.semi_infinite_polymers_provider A Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
