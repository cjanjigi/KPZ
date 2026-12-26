module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Proofs.RealizationTransfer.Band

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Accepted interface: `KPZErgodicity.RealizationTransfer.Proofs.noise_band_comap_le_provider`. -/
theorem noise_band_comap_le_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (π : Ω → Ω') (hπ : MeasurePreserving π A.probability A'.probability)
    (hW : ∀ f, A.noise f =ᵐ[A.probability] A'.noise f ∘ π) (a b : EReal) (hab : a < b) :
    (GreensCDRP.noiseSigma A'.probability A'.noise a b hab).comap π ≤
      GreensCDRP.noiseSigma A.probability A.noise a b hab :=
by
  exact KPZErgodicity.RealizationTransfer.Proofs.noise_band_comap_le_provider A A' π hπ hW a b hab

end KPZErgodicity.RealizationTransfer

end
