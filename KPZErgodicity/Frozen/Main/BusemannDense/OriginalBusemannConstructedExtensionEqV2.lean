-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Main.Provider.BusemannDense.R5.OriginalBusemannConstructedExtensionEqV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The transfer in `cor:what->w` identifies each constructed law and signed extension on the space `Omhat2`. -/
theorem original_busemann_constructed_extension_eq_v2
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann_v2 D P.1 W Z B)
    (BM : Measure C(ℝ, ℝ))
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun b => b) BM 1 0)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hν : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.original_busemann_constructed_extension_eq_v2_provider D ι P W hW hrecall Z hZ B hB BM hBM ν hν F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
