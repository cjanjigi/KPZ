module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.BusemannDense.IsExtendedPointBusemannLimitEvent
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2
public import KPZErgodicity.Main.Provider.BusemannDense.R2.IsOriginalNoiseBusemannV2RatIff

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Rational specialization of the point-limit pullback in `cor:what->w`, using `extended_busemann_eq_original_ae_v2_provider` and
`is_original_noise_busemann_v2_rat_iff_provider`. -/
theorem extended_busemann_eq_original_ae_v2_rat_provider
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes))
    [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (HermiteSobolev.completedSigma P)
      extendedBase (extendedProbability ν) (HermiteSobolev.completedMeasure P))
    (F : ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex rationalBusemannSlopes, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧
      F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) :=
by
  -- Convert the rational reconstruction hypothesis and specialize the dense result.
  exact extended_busemann_eq_original_ae_v2_provider rationalBusemannSlopes P W Z B ((is_original_noise_busemann_v2_rat_iff_provider P W Z B).2 hB) ν hbase F hF hag hpoint

end KPZErgodicity

end
