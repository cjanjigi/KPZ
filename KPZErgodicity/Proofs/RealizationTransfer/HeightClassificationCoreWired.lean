module

public import KPZErgodicity.Proofs.RealizationTransfer.HeightClassificationCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.HeightEvolutionLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer the ergodic height tuple classification of `thm:KPZinv-n.ii`. -/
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
  ergodic_height_tuple_classification_provider_of_deps canonical_pair_ae
    busemann_version_measurable_provider height_tuple_path_law_eq_provider A Z hZ B hB n

end KPZErgodicity.RealizationTransfer.Proofs
end
