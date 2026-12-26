module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Main.Provider.BusemannDense.R6.OriginalBusemannPointExtensionV2
public import KPZErgodicity.Main.Provider.BusemannDense.R2.IsOriginalNoiseBusemannV2RatIff

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Rational specialization of the existential point extension in `cor:what->w`, using `original_busemann_point_extension_v2_provider` and
`is_original_noise_busemann_v2_rat_iff_provider`. -/
theorem original_busemann_point_extension_v2_rat_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ (BM : Measure C(ℝ, ℝ)) (_ : IsProbabilityMeasure BM)
      (ν : Measure (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes))
      (_ : IsProbabilityMeasure ν)
      (F : ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes → SignedCocycle),
      PathLaws.is_two_sided_brownian_with_drift (fun b => b) BM 1 0 ∧
      is_cesaro_limit_law P BM rationalBusemannSlopes Z ν ∧
      ν.map extendedBase = P.1 ∧ is_dense_signed_extension ν F ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p)) :=
by
  -- Convert the rational reconstruction hypothesis and specialize the dense result.
  exact original_busemann_point_extension_v2_provider rationalBusemannSlopes ι P W hW hrecall Z hZ B ((is_original_noise_busemann_v2_rat_iff_provider P.1 W Z B).2 hB)

end KPZErgodicity

end
