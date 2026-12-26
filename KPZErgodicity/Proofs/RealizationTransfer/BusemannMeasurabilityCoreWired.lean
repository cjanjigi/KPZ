module

public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCore
public import KPZErgodicity.Proofs.RealizationTransfer.OriginalBusemannCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Every version in `cor:what->w` is measurable in the ambient and augmented
noise fields of `sec:prob-space`. -/
theorem busemann_version_measurable_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    Measurable B ∧
      @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
        signedCocycleSigma B :=
  busemann_version_measurable_provider_of_deps exists_original_noise_busemann_provider
    original_noise_busemann_ae_eq_comp_provider A Z hZ B hB

/-- Every Borel field event of `thm:tot-erg` pulls back to the augmented noise field. -/
theorem busemann_field_event_measurable_provider {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B)
    (A : Set SignedCocycle) (hA : @MeasurableSet _ signedCocycleSigma A) :
    @MeasurableSet _ (GreensCDRP.noiseSigma R.probability R.noise ⊥ ⊤ bot_lt_top) (B ⁻¹' A) :=
  busemann_field_event_measurable_provider_of_deps exists_original_noise_busemann_provider
    original_noise_busemann_ae_eq_comp_provider R Z hZ B hB A hA

end KPZErgodicity.RealizationTransfer.Proofs

end
