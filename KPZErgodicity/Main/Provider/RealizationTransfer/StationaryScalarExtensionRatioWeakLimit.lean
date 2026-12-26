module

public import KPZErgodicity.Proofs.RealizationTransfer.ScalarWeakCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Provider for `KPZErgodicity.RealizationTransfer.stationary_scalar_extension_ratio_weak_limit`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.stationary_scalar_extension_ratio_weak_limit_provider`. -/
theorem stationary_scalar_extension_ratio_weak_limit_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    let M := A.sheModel Z hZ
    ∃ S : QuotientEvolution Ω,
      IsSols Z S ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial A.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ∃ (μ : Measure State) (hμ : IsProbabilityMeasure μ),
          Measure.map continuousStateClass μ = ν ∧
          AppendixCExtension.is_ergodic_initial M μ ∧
          ∃ (η : Measure AppendixCExtension.Gamma) (hη : AppendixCExtension.IsExtension M μ η),
          IsCutProductLaw M ⟨μ, hμ⟩ ⟨η, hη.1⟩ ∧
          ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ m : Set.Ioi (0 : ℝ),
                ∃ L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                  (L : Measure C(ScalarRatioWindow m, ℝ)) =
                    Measure.map
                      (fun ω => busemannRatioWindow (B ω) lam m)
                      A.probability ∧
                  HasRatioWindowLimit η m L) :=
by apply KPZErgodicity.RealizationTransfer.Proofs.stationary_scalar_extension_ratio_weak_limit_provider; assumption

end KPZErgodicity.RealizationTransfer

end
