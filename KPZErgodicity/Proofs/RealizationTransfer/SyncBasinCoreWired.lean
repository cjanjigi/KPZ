module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncBasinCore
public import KPZErgodicity.Proofs.RealizationTransfer.SampledLineCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The pullback limit asserted by `1f1s-cv` in `thm:1f1s.att` follows by applying the Lean input `sampled_line_attraction_provider` to shifted basin representatives. -/
theorem basin_pullback_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam sig, lam ∉ exceptionalSlopes (B ω) →
      HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig) := by
  exact basin_pullback_ae_of_deps sampled_line_attraction_provider M B hB N D hD A hA T hT hunbounded

end KPZErgodicity.RealizationTransfer.Proofs

end
