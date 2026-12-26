module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncLineCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer the common line event of `eq:buslim2` and `l2p-bnds` to the realization. -/
theorem line_ratios_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B) :
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      (lam ∉ exceptionalSlopes (B ω) →
        ∃ heq : lam ∈ equalSignDomain (B ω),
          is_line_busemann_limit (M.green ω) (B ω) ⟨lam, heq⟩ F) ∧
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
          ∀ x : ℝ, ∃ v : ℝ,
            is_line_source_ratio (M.green ω) F r 0 0 0 x v ∧
            v ≤ K * Real.exp (c * |x|) := by
  exact line_ratios_ae_of_deps canonical_pair_ae M B hB

end KPZErgodicity.RealizationTransfer.Proofs

end
