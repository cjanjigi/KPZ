module

public import KPZErgodicity.Proofs.RealizationTransfer.ScalarStaticCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.TupleEvolutionLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer the locally uniform static scalar ratio limit of `bb407` to an admissible
realization using
`canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE) and
`tuple_path_law_eq_of_green_law` (KM-PROVE-RT-TUPLE-EVOL). -/
theorem stationary_scalar_static_ratio_limit_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ S : QuotientEvolution Ω,
      IsSols Z S ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial A.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
          (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ᵐ p : Ω × AppendixD.RadonQuotient
                ∂(A.probability.prod ν),
                ∃ hlam : lam ∈ equalSignDomain (B p.1),
                  ∀ f : AppendixCExtension.Profile,
                    continuousStateClass (AppendixCExtension.normalize f) = p.2 →
                    is_line_busemann_limit (Z p.1) (B p.1) ⟨lam,hlam⟩
                      (AppendixC.stationaryDatum (positiveStaticProfile f))) := by
  exact stationary_scalar_static_ratio_limit_provider_of_deps
    canonical_pair_ae tuple_path_law_eq_of_green_law A Z hZ B hB

end KPZErgodicity.RealizationTransfer.Proofs

end
