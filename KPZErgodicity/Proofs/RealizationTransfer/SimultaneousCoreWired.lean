module

public import KPZErgodicity.Proofs.RealizationTransfer.SimultaneousCore
public import KPZErgodicity.Proofs.RealizationTransfer.SyncFamilyCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncShiftCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncBasinCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The simultaneous attraction assertions of `thm:1f1s` hold for the supplied cocycle. -/
theorem simultaneous_attraction_of_cocycle_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) :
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
          (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam)

 := by
  exact simultaneous_attraction_of_cocycle_provider_of_deps
    exists_past_attractor_family shifted_profile_coordinates basin_pullback_ae canonical_pair_ae
    M B hB N D hD

end KPZErgodicity.RealizationTransfer.Proofs

end
