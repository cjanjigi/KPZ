module

public import KPZErgodicity.Proofs.RealizationTransfer.HeightClassificationCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Provider for `KPZErgodicity.RealizationTransfer.ergodic_height_tuple_classification`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.ergodic_height_tuple_classification_provider`. -/
theorem ergodic_height_tuple_classification_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H lam := heightPathLaw (densityPathLaw A.probability B lam hm (hdom lam))
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    let M := A.sheModel Z hZ
    ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
      is_ergodic_height_tuple_initial M ν →
      ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
        (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (am i) (ap i)) ∧
        ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
          (∀ i, am i = ap i) ∧ ν = heightClassLaw (H am) 0) :=
by apply KPZErgodicity.RealizationTransfer.Proofs.ergodic_height_tuple_classification_provider; assumption

end KPZErgodicity.RealizationTransfer

end
