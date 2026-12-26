module

public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.PolymerLimits.HasBackwardSlope
public import KPZErgodicity.Frozen.Main.PolymerLimits.PointPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.LinePolymerWindowLimit
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Main.Provider.PolymerLimits.BackwardPolymerThermodynamicLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The fixed-slope limits in `lm:sem-pol`, assuming
`backward_polymer_thermodynamic_limits_provider` from `KM-PROVE-MAIN-BACKWARD-LIMITS`. -/
theorem backward_polymer_limits_fixed_slope_provider_of_deps
    (hlimits : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
          ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
            ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
              ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
                is_backward_polymer (Z ω) (B ω) lam sig t y Q →
                point_polymer_window_limit (Z ω) s t y hst p Q ∧
                line_polymer_window_limit (Z ω) s t y hst f Q) :
    ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        lam ∉ exceptionalSlopes (B ω) ∧
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q := by
  intro ι P W hW hrecall Z hZ B hB lam
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨E, hEm, hEone, hE⟩ := hlimits ι P W hW hrecall Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hEone)
  -- Intersect the thermodynamic event with sign agreement at the fixed slope.
  have hjoint : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ω ∈ E ∧ lam ∈ equalSignDomain (B ω) := by
    filter_upwards [hEae,
      original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB lam] with ω he hs
    exact ⟨he, hs⟩
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hjoint)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω
  have hw := Classical.byContradiction (fun hn => hω (hNsub hn))
  obtain ⟨he, hs⟩ := hw
  -- Sign agreement excludes exceptional slopes and preserves the same polymer law.
  have hn : lam ∉ exceptionalSlopes (B ω) := by
    intro hex
    obtain ⟨s, x, t, y, hne⟩ := hex
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) hs)
  exact ⟨hn, hE ω he lam hn⟩

/-- The fixed-slope backward polymer limits in `lm:sem-pol`, using the
thermodynamic-limit event from `th:weak-cv`. -/
theorem backward_polymer_limits_fixed_slope_provider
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      lam ∉ exceptionalSlopes (B ω) ∧
      ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
        ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
          ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
            is_backward_polymer (Z ω) (B ω) lam sig t y Q →
            point_polymer_window_limit (Z ω) s t y hst p Q ∧
            line_polymer_window_limit (Z ω) s t y hst f Q := by
  exact backward_polymer_limits_fixed_slope_provider_of_deps
    backward_polymer_thermodynamic_limits_provider ι P W hW hrecall Z hZ B hB lam

end KPZErgodicity
end
