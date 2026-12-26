module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncCompetitorCore
public import KPZErgodicity.Proofs.RealizationTransfer.SyncBasinCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- At a fixed slope, an invariant competitor with the required growth equals
 the minus attractor almost surely (KE20, `cor:1f1s`). -/
theorem invariant_competitor_eq {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (lam : ℝ) (g : Ω → State) (hg : is_she_invariant_graph D g)
    (hgrowth : ∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) :
    g =ᵐ[M.probability] fun ω => A ω lam .minus := by
  exact invariant_competitor_eq_of_deps basin_pullback_ae canonical_pair_ae
    M B hB N D hD A hA lam g hg hgrowth

end KPZErgodicity.RealizationTransfer.Proofs

end
