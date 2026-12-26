module

public import KPZErgodicity.Main.Provider.BusemannDense.R9.FixedSlopeRatioLimit
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- On the canonical Green field, `cor:Busp2p` and the one-sided limits in `Buscont`
give compatibility of the reconstructions in `cor:what->w`. -/
theorem is_original_noise_busemann_of_v2_provider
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
    is_original_noise_busemann P.1 W Z B := by
  -- Choose the rational reconstruction and read its limits along D.
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  obtain ⟨hne, hcount, hdense, hm, hw, hfactor, hlimits⟩ := hB
  have hB₀dense := original_noise_busemann_dense_limits_v2 D hcount ι P W hW hrecall Z hZ B₀ hB₀
  obtain ⟨hm₀, hw₀, hfactor₀, hlimits₀⟩ := hB₀
  have hB₀v2 : is_original_noise_busemann_v2 D P.1 W Z B₀ :=
    ⟨hne, hcount, hdense, hm₀, hw₀, hfactor₀, hB₀dense⟩
  -- Equality of ray limits, endpoint continuity, and signed side limits identify the fields.
  have heq := original_noise_busemann_ae_unique_v2_provider D P.1 W Z B B₀
    ⟨hne, hcount, hdense, hm, hw, hfactor, hlimits⟩ hB₀v2
  -- Transfer the rational limit clauses and use the supplied field's measurability and factor.
  refine ⟨hm, hw, hfactor, ?_⟩
  filter_upwards [heq, hlimits₀] with ω hω hωlimits
  rw [hω]
  exact hωlimits

end KPZErgodicity

end
