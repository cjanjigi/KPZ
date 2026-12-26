module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Frozen.Main.StaticData.StationaryDatumMemInitialDataClassOfLocallyBoundedAboveLog
public import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The static specialization of the line Busemann limit in `specialW`.
Assumes the `eq:buslim2` result from `KM-PROVE-MAIN-LINE`; the datum adapter
is `stationary_datum_mem_initial_data_class_of_locally_bounded_above_log`.
Source: `specialW`. -/
theorem static_busemann_limits_provider_of_deps
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (_hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (_hB : is_original_noise_busemann P.1 W Z B)
    (h_line : ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ (lam : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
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
            is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ f) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ g ∈ staticInitialDataClass lam,
            is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g) := by
  -- Retain the measurable full-measure event supplied by the line theorem.
  obtain ⟨E, hEmeas, hEone, hEline⟩ := h_line
  refine ⟨E, hEmeas, hEone, ?_⟩
  intro ω hω lam hlam
  -- Apply the line limit after fixing the slope's equal-sign witness.
  obtain ⟨hlam_domain, hlimit⟩ := hEline ω hω |>.2 lam hlam
  refine ⟨hlam_domain, ?_⟩
  intro g hg
  -- Static data satisfy the initial-data hypotheses by the specialW adapter.
  have hclass : AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam := by
    exact stationary_datum_mem_initial_data_class_of_locally_bounded_above_log
      lam g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
  exact hlimit (AppendixC.stationaryDatum g) hclass

/-- Static initial data inherit the line Busemann limit on one full-measure event.
Source: `specialW`. -/
theorem static_busemann_limits_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ g ∈ staticInitialDataClass lam,
            is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g) := by
  exact static_busemann_limits_provider_of_deps ι P W hW hrecall Z hZ B hB
    (line_busemann_limits_provider ι P W hW hrecall Z hZ B hB)

end KPZErgodicity

end
