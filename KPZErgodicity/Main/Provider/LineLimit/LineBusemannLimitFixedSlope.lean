module

public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties
public import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

/-- Corollary `cor:Busp2l` uses `l2p-buslim` (KM-PROVE-MAIN-LINE's
`line_busemann_limits_provider`) for the common event in `eq:buslim2`, and
`th:La:b` for nonexceptionality at the fixed slope. The shared event
intersects the line-limit event with the full-measure event of
nonexceptionality at that slope. -/
theorem line_busemann_limit_fixed_slope_provider_of_deps
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (h_line_busemann_limits_provider :
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        (∀ (lam : ℝ) (f : AppendixC.InitialDatum),
          f ∈ AppendixC.initialDataClass lam →
          ∀ C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
            ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
              ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                is_line_source_ratio (Z ω) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                is_flank_recovery_sum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
                is_flank_recovery_sum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
                ratio ≤ (1 + eps) ^ 3 * upper ∧
                (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio) ∧
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
          ∃ hlam : lam ∈ equalSignDomain (B ω),
            ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
              is_line_busemann_limit (Z ω) (B ω) ⟨lam, hlam⟩ f)
    (lam : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
        ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
          is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ f := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  -- Choose the symmetry actions required by the fixed-slope nullity theorem.
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions ι U
  let R : HermiteSobolev.TestActions ι U := ⟨r, hr⟩
  obtain ⟨Eline, hElineMeas, hElineOne, hline⟩ := h_line_busemann_limits_provider
  -- The sealed fixed-slope nullity theorem supplies a full event before data vary.
  have hexceptional :=
    (exceptional_slopes_properties_provider ι U R P W hW hrecall Z hZ B hB).2.1 lam
  let E := Eline ∩ (exceptionalSlopeEvent B lam)ᶜ
  refine ⟨E, hElineMeas.inter hexceptional.1.compl, ?_, ?_⟩
  · have hlineAe : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ Eline :=
      (mem_ae_iff_prob_eq_one hElineMeas).2 hElineOne
    have hgoodAe : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        ω ∉ exceptionalSlopeEvent B lam :=
      ae_iff.mpr (by simpa using hexceptional.2)
    have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
      Filter.Eventually.and hlineAe hgoodAe
    exact (mem_ae_iff_prob_eq_one (hElineMeas.inter hexceptional.1.compl)).1 hEae
  · intro ω hω
    have hωline : ω ∈ Eline := hω.1
    have hωgood : lam ∉ exceptionalSlopes (B ω) := by
      simpa [exceptionalSlopeEvent] using hω.2
    have hlimits := (hline ω hωline).2 lam hωgood
    exact hlimits

/-- Provider export for `eq:buslim2`, using `l2p-buslim` for its common event. -/
theorem line_busemann_limit_fixed_slope_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
        ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
          is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ f := by
  exact line_busemann_limit_fixed_slope_provider_of_deps
    ι P W hW hrecall Z hZ B hB
    (line_busemann_limits_provider ι P W hW hrecall Z hZ B hB) lam

end KPZErgodicity
end
