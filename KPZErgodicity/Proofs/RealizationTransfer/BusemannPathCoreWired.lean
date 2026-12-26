module

public import KPZErgodicity.Proofs.RealizationTransfer.BusemannPathCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Every reconstructed original noise Busemann field obeys the cocycle law (`main:Bus`). -/
theorem original_noise_busemann_cocycle_ae_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B) :
    ∀ᵐ ω ∂P, busemann_cocycle_identity (B ω) := by
  exact original_noise_busemann_cocycle_ae_provider_of_deps canonical_pair_ae P W hW Z hZ B hB

/-- A common full event carries the polymer family of `lm:sem-pol`. -/
theorem semi_infinite_polymers_provider {Ω : Type*} [MeasurableSpace Ω]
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
        signed_polymer_window_limit (Z ω) (B ω) s t y lam side (Q lam side t y) := by
  exact semi_infinite_polymers_provider_of_deps canonical_pair_ae A Z hZ B hB

/-- Each polymer law on the common event is uniquely characterized (`sem-pol.a`). -/
theorem exists_unique_backward_polymer_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧ ∀ ω ∈ E,
      ∀ lam sig t y, ∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q := by
  exact exists_unique_backward_polymer_provider_of_deps canonical_pair_ae A Z hZ B hB

end KPZErgodicity.RealizationTransfer.Proofs

end
