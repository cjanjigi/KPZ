module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
import KPZErgodicity.Main.Provider.BusemannDense.R9.FixedSlopeRatioLimit
import KPZErgodicity.Main.Provider.BusemannDense.R10.ExistsRawGreenAeEqOnCanonicalCompletion
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The reconstruction in `cor:what->w` is compatible with the completed laws used
in `cor:1f1s` and `thm:1f1s`. Whole-field Green equality transfers the point limits
in `eq:buslimhat`, and the signed limits in `Busconthat` identify the full process. -/
theorem is_original_noise_busemann_of_v2_completed_provider
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual),
      GreensCDRP.IsWhiteNoise (HermiteSobolev.completedMeasure P.1) W →
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω) →
    ∀ (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual),
      GreensCDRP.IsNormalizedGreenField (HermiteSobolev.completedMeasure P.1) W Z →
    ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann_v2 D P.1 W Z B →
      is_original_noise_busemann P.1 W Z B := by
  intro W hW hrecall Z hZ B hB
  -- Choose raw canonical inputs whose Green field agrees on the completed law.
  obtain ⟨W₀, Z₀, hW₀, hrecall₀, hZ₀, hgreen⟩ :=
    exists_raw_green_ae_eq_on_canonical_completion_provider ι P W hW hrecall Z hZ
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall₀ Z₀ hZ₀
  obtain ⟨_, hcount, hdense, hm, hw, hfactor, hlimits⟩ := hB
  -- Read the reference's fixed-slope point limits and signed limits along D.
  have hB₀dense := original_noise_busemann_dense_limits_v2
    D hcount ι P W₀ hW₀ hrecall₀ Z₀ hZ₀ B₀ hB₀
  obtain ⟨_, _, _, hlimits₀⟩ := hB₀
  -- Keep the supplied process's measurability and Green factorization.
  refine ⟨hm, hw, hfactor, ?_⟩
  filter_upwards [hgreen, hlimits, hB₀dense, hlimits₀] with
    ω hωgreen hωlimits hωdense hωlimits₀
  -- Whole-field equality gives the same guarded ratios for both reconstructions.
  have hratio (a : D) : is_dense_green_ratio_limit_v2 (Z ω) a.1 (B₀ ω a.1 .minus) := by
    rw [hωgreen]
    exact hωdense.1 a
  -- Ray-limit uniqueness and endpoint continuity identify the cocycles on D.
  have heval : (fun a : DenseSlopeIndex D => B ω a.1 .minus) =
      (fun a : DenseSlopeIndex D => B₀ ω a.1 .minus) := by
    funext a
    exact dense_green_ratio_limit_unique_v2 (hωlimits.1 a) (hratio a)
  -- One-sided limit uniqueness identifies every slope, sign and endpoint.
  have hBω : B ω = B₀ ω := by
    funext lam sig
    apply ContinuousMap.ext
    intro q
    have hside₀ := hωdense.2 lam sig q
    rw [← heval] at hside₀
    exact dense_signed_limit_unique_v2 hdense (hωlimits.2 lam sig q) hside₀
  -- Transfer the rational ray limits and signed limits to the supplied process.
  rw [hωgreen, hBω]
  exact hωlimits₀

end KPZErgodicity

end
