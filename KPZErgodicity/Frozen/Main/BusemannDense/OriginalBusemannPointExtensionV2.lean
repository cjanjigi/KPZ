-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Main.Provider.BusemannDense.R6.OriginalBusemannPointExtensionV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The construction and identification in `cor:what->w` for the space of `Omhat2`. -/
theorem original_busemann_point_extension_v2
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann_v2 D P.1 W Z B) :
    ∃ (BM : Measure C(ℝ, ℝ)) (_ : IsProbabilityMeasure BM)
      (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
      (_ : IsProbabilityMeasure ν)
      (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle),
      PathLaws.is_two_sided_brownian_with_drift (fun b => b) BM 1 0 ∧
      is_cesaro_limit_law P BM D Z ν ∧
      ν.map extendedBase = P.1 ∧ is_dense_signed_extension ν F ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.original_busemann_point_extension_v2_provider D ι P W hW hrecall Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
