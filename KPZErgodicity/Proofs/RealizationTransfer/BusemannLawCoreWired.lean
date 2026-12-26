module

public import KPZErgodicity.Proofs.RealizationTransfer.BusemannLawCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The Busemann versions in `cor:what->w` have the same signed law. -/
theorem busemann_law_eq_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z')
    (B : Ω → SignedCocycle) (B' : Ω' → SignedCocycle)
    (hB : ∃ D, Reconstructs D A.probability Z B)
    (hB' : ∃ D, Reconstructs D A'.probability Z' B') :
    ∃ (hm : Measurable B) (hm' : Measurable B'),
      signedLaw A.probability B hm = signedLaw A'.probability B' hm' :=
  busemann_law_eq_provider_of_deps canonical_pair_ae busemann_version_measurable_provider
    A A' Z Z' hZ hZ' B B' hB hB'

/-- The zero-one conclusion of `thm:tot-erg` holds for each admissible realization. -/
theorem busemann_totally_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (A₀ : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A₀.probability A₀.noise Z)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D A₀.probability Z B)
    (r z : ℝ) (hrz : (r,z) ≠ (0,0)) (A : Set SignedCocycle)
    (hA : @MeasurableSet _ signedCocycleSigma A)
    (hinv : signed_shift_invariant r z A) :
    A₀.probability (B ⁻¹' A) = 0 ∨ A₀.probability (B ⁻¹' A) = 1 :=
  busemann_totally_ergodic_provider_of_deps canonical_pair_ae A₀ Z hZ B hB r z hrz A hA hinv

end KPZErgodicity.RealizationTransfer.Proofs

end
