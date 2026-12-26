module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R9.FixedSlopeRatioLimit
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

/-- The Green factor of `cor:what->w` gives an original-noise process for the slope set
of `Omhat2`. Use the reconstruction from `exists_original_noise_busemann_provider`
and the common event from `original_noise_busemann_dense_limits_v2`. -/
theorem exists_original_noise_busemann_v2_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann_v2 D P.1 W Z B := by
  -- Use the original-noise reconstruction of `cor:what->w` with its Green factor.
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  have hcount : D.Countable := Set.to_countable D
  -- Read `eq:buslimhat` on D and restrict `Buscont` to D on the same event.
  have hlimits := original_noise_busemann_dense_limits_v2 D hcount ι P W hW hrecall Z hZ B hB
  obtain ⟨hcompleted, hnoise, hfactor, _⟩ := hB
  exact ⟨B, hdense.nonempty, hcount, hdense, hcompleted, hnoise, hfactor, hlimits⟩

end KPZErgodicity

end
