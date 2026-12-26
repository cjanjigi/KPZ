-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The identification in `cor:what->w` on the space of `Omhat2`, for a countable dense slope set. -/
theorem extended_busemann_eq_original_ae_v2
    (D : Set ℝ)
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann_v2 D P W Z B)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (HermiteSobolev.completedSigma P)
      extendedBase (extendedProbability ν) (HermiteSobolev.completedMeasure P))
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧
      F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.extended_busemann_eq_original_ae_v2_provider D P W Z B hB ν hbase F hF hag hpoint
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
