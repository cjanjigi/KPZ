module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalFactorCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Provider for `KPZErgodicity.RealizationTransfer.exists_canonical_noise_factor`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.exists_canonical_noise_factor_provider`. -/
theorem exists_canonical_noise_factor_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ π : Ω → HDual,
      @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
        A.probability (completedMeasure P.1) ∧
      (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
      Z =ᵐ[A.probability] Z₀ ∘ π ∧
      ∀ (R : TestActions ι A.U) (q : Symmetry),
        π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π :=
by exact KPZErgodicity.RealizationTransfer.Proofs.exists_canonical_noise_factor_provider A Z hZ ι P W₀ hW₀ hrecall Z₀ hZ₀

end KPZErgodicity.RealizationTransfer

end
