module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncBorelCore
public import KPZErgodicity.Proofs.RealizationTransfer.SyncLineCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The forward and sampled pullback Borel limits of `cor:1f1s` hold for a fixed slope. -/
theorem fixed_slope_borel_limits {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (lam : ℝ) (f : Ω → State)
    (hf : ∀ᵐ ω ∂M.probability,
      IsAttractorClass (B ω) lam .minus (f ω) ∧ IsAttractorClass (B ω) lam .plus (f ω))
    (hgraph : is_she_invariant_graph D f) :
    (∀ g ∈ borelSlopeClass lam, HasForwardLimit M D hD.1 g f) ∧
    ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
      ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
        ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
          HasSampledPullbackLimit M T hunbounded ω g (f ω) := by
  exact fixed_slope_borel_limits_of_deps line_ratios_ae canonical_pair_ae M B hB N D hD lam f hf hgraph

end KPZErgodicity.RealizationTransfer.Proofs

end
