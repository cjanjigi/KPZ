module

public import KPZErgodicity.Proofs.RealizationTransfer.FixedSlopeCore
public import KPZErgodicity.Proofs.RealizationTransfer.SyncFamilyCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncShiftCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncCompetitorCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncBorelCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Fixed-slope synchronization for the supplied cocycle, `cor:1f1s`. -/
theorem fixed_slope_synchronization_of_cocycle_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (lam : ℝ) :
    ∃ f : Ω → AppendixCExtension.State,
      (∀ᵐ ω ∂M.probability,
        IsAttractorClass (B ω) lam .minus (f ω) ∧
        IsAttractorClass (B ω) lam .plus (f ω)) ∧
      is_she_invariant_graph D f ∧
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam) ∧
      (∀ g : Ω → AppendixCExtension.State,
        is_she_invariant_graph D g →
        (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam,
        HasForwardLimit M D hD.1 g f) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            HasSampledPullbackLimit M T hunbounded ω g (f ω)

 := by
  exact fixed_slope_synchronization_of_cocycle_provider_of_deps
    exists_past_attractor_family shifted_profile_coordinates invariant_competitor_eq
    fixed_slope_borel_limits canonical_pair_ae M B hB N D hD lam

end KPZErgodicity.RealizationTransfer.Proofs

end
