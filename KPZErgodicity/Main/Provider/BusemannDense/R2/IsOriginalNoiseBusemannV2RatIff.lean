module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Ratio
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Slopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The reconstruction in `cor:what->w` specializes to the rational-slope predicate,
using `is_dense_green_ratio_limit_v2_rat_provider` for the ray limits. -/
theorem is_original_noise_busemann_v2_rat_iff_provider
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) :
    is_original_noise_busemann_v2 rationalBusemannSlopes P W Z B ↔
      is_original_noise_busemann P W Z B := by
  constructor
  -- Restrict the dense-slope event to rational casts; the other clauses are shared.
  · rintro ⟨_, _, _, hm, hn, hf, hlim⟩
    refine ⟨hm, hn, hf, ?_⟩
    filter_upwards [hlim] with ω hω
    refine ⟨?_, hω.2⟩
    intro lam
    exact (is_dense_green_ratio_limit_v2_rat_provider (Z ω) lam _).mp
      (hω.1 ⟨(lam : ℝ), ⟨lam, rfl⟩⟩)
  -- Zero witnesses nonemptiness, and each member of the cast range has a rational index.
  · rintro ⟨hm, hn, hf, hlim⟩
    refine ⟨⟨((0 : ℚ) : ℝ), ⟨0, rfl⟩⟩, countable_rationalBusemannSlopes_provider,
      dense_rationalBusemannSlopes_provider, hm, hn, hf, ?_⟩
    filter_upwards [hlim] with ω hω
    refine ⟨?_, hω.2⟩
    rintro ⟨lam, q, rfl⟩
    exact (is_dense_green_ratio_limit_v2_rat_provider (Z ω) q _).mpr (hω.1 q)

end KPZErgodicity
end
