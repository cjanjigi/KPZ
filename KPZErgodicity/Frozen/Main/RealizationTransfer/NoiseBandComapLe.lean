-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Main.Provider.RealizationTransfer.NoiseBandComapLe

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- In `sec:prob-space`, the raw null-completed noise band on [a,b] pulls back
into the raw null-completed band on the same interval. -/
theorem noise_band_comap_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (π : Ω → Ω') (hπ : MeasurePreserving π A.probability A'.probability)
    (hW : ∀ f, A.noise f =ᵐ[A.probability] A'.noise f ∘ π) (a b : EReal) (hab : a < b) :
    (GreensCDRP.noiseSigma A'.probability A'.noise a b hab).comap π ≤
      GreensCDRP.noiseSigma A.probability A.noise a b hab :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.noise_band_comap_le_provider A A' π hπ hW a b hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
