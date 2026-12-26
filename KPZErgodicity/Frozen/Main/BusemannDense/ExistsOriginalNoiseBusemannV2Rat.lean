-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.BusemannDense.R13.ExistsOriginalNoiseBusemannV2Rat

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Rational specialization of the existence conclusion in `cor:what->w`. -/
theorem exists_original_noise_busemann_v2_rat
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle, is_original_noise_busemann P.1 W Z B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_original_noise_busemann_v2_rat_provider ι P W hW hrecall Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
