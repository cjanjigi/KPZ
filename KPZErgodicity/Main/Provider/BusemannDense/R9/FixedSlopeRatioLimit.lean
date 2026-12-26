module

public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimitFixedSlope
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2
public import KPZErgodicity.Main.GreenReconstruction.SignedSideLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The fixed-slope event of `point_busemann_limit_fixed_slope_provider` gives sign
agreement and the guarded ray limit of `eq:buslimhat` on the completed measure,
by `dense_green_ratio_limit_of_uniform_point_source_v2`. -/
theorem dense_green_ratio_limit_fixed_slope_v2
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      lam ∈ equalSignDomain (B ω) ∧
      is_dense_green_ratio_limit_v2 (Z ω) lam (B ω lam .minus) := by
  -- View the fixed-slope point-limit event as an almost-everywhere statement.
  obtain ⟨E, hEm, hEone, hpoint⟩ :=
    point_busemann_limit_fixed_slope_provider ι P W hW hrecall Z hZ B hB lam
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  -- Restrict the uniform point-source limit to the guarded ray at this slope.
  filter_upwards [hEae] with ω hω
  obtain ⟨hsign, hlimit⟩ := hpoint ω hω
  exact ⟨hsign, dense_green_ratio_limit_of_uniform_point_source_v2 (Z ω) (B ω) lam hsign hlimit⟩

/-- On a single completed-measure event, `dense_green_ratio_limit_fixed_slope_v2`
gives the ray limits at every slope in the countable set `D`, and
`original_noise_busemann_signed_side_limit` gives both signed limits along `D`
at every real slope and endpoint pair. -/
theorem original_noise_busemann_dense_limits_v2
    (D : Set ℝ) (hcount : D.Countable)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      (∀ a : D, is_dense_green_ratio_limit_v2 (Z ω) a.1 (B ω a.1 .minus)) ∧
      ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
        dense_signed_limit D (fun mu => B ω mu.1 .minus) lam sig q (B ω lam sig q) := by
  -- Intersect the fixed-slope events using countability of the subtype.
  let : Countable D := hcount.to_subtype
  have hratio : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ a : D, is_dense_green_ratio_limit_v2 (Z ω) a.1 (B ω a.1 .minus) :=
    ae_all_iff.mpr fun a =>
      (dense_green_ratio_limit_fixed_slope_v2 ι P W hW hrecall Z hZ B hB a.1).mono
        (fun _ h => h.2)
  -- Restrict each full real-slope limit by composing with the inclusion of D.
  let : IsProbabilityMeasure P.1 := P.property.1
  have hside := original_noise_busemann_signed_side_limit P.1 W Z B hB
  filter_upwards [hratio, hside] with ω hωratio hωside
  refine ⟨hωratio, ?_⟩
  rintro lam sig ⟨⟨s, x⟩, ⟨t, y⟩⟩
  have h := hωside s x t y lam .minus
  cases sig with
  | minus => exact h.1.comp tendsto_comap
  | plus => exact h.2.comp tendsto_comap

end KPZErgodicity

end
