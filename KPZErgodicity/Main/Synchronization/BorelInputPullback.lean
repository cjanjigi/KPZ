module

public import KPZErgodicity.Main.Synchronization.PositiveTimeBorelReadouts
public import KPZErgodicity.Frozen.Main.Synchronization.PositiveSampledInfinity
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
import KPZErgodicity.Main.Synchronization.LineRatiosOneEvent
import KPZErgodicity.Main.Synchronization.GuardedRatioStateConvergence
import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped NNReal Topology

private theorem borel_shifted_value_integral
    (z z' : GreensCDRP.NormalizedGreenFunction) (t x : ℝ) (ht : 0 < t)
    (g : ℝ → AppendixC.PositiveReal) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0)
    (hgreen : ∀ y : ℝ, GreensCDRP.greenFunction z' 1 0 y t x ht =
      AppendixC.green z r.1 y 0 x hr)
    (v : ℝ) (hv : GreensCDRP.she_solution_value z' 1 0 t x ht (fun y => (g y : ℝ)) v) :
    AppendixC.positive_finite_integral
      (fun y => AppendixC.green z r.1 y 0 x hr * (g y : ℝ)) Set.univ ∧
    (∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (g y : ℝ)) = v := by
  obtain ⟨_, _, _, hint, hvpos, _, hvalue⟩ := hv
  -- Covariance preserves the integrand, hence its integrability and positive integral.
  have heq : (fun y => AppendixC.green z r.1 y 0 x hr * (g y : ℝ)) =
      (fun y => GreensCDRP.greenFunction z' 1 0 y t x ht * (g y : ℝ)) := by
    funext y
    rw [hgreen y]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [integrableOn_univ, heq]
    exact hint
  · rw [setIntegral_univ, heq, ← hvalue]
    exact hvpos
  · rw [setIntegral_univ, heq, ← hvalue]

/-- The pullback limit in `1f1s-tmp` of `cor:1f1s`(b), with the positive-time
Borel readout of KM-E9. On one event for the sampled times, every Borel slope
datum has normalized SHE states converging to the fixed-slope attractor. -/
theorem borel_input_pullback
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (lam : ℝ) (f : HermiteSobolev.HDual → State)
      (_hf : ∀ᵐ ω ∂M.probability,
        is_attractor_state (B ω) lam .minus (f ω) ∧
        is_attractor_state (B ω) lam .plus (f ω)),
    ∀ (T : Set ℝ≥0), T.Countable → ¬ BddAbove T →
      ∃ E : Set HermiteSobolev.HDual, MeasurableSet E ∧ M.probability E = 1 ∧
        ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
          ∃ U : PositiveSampledTime T → State,
            (∀ t, is_positive_time_borel_she_state
              (M.green (M.noiseShift (-(t.1 : ℝ)) ω)) ⟨(t.1 : ℝ), t.2.2⟩ g (U t)) ∧
            Tendsto U (positiveSampledInfinity T) (𝓝 (f ω)) := by
  classical
  intro M hP hrecall B hB lam f hf T hT _hUnbounded
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : Countable T := hT.to_subtype
  -- Transfer the deterministic-slope sign agreement of `th:La.b` to the model.
  obtain ⟨W, Z, B₀, hW, hrec, hZ, hB₀, _, hfields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  have hSign : ∀ᵐ ω ∂M.probability, lam ∉ exceptionalSlopes (B ω) := by
    have h := original_noise_busemann_fixed_slope_sign_eq ι P W hW hrec Z hZ B₀ hB₀ lam
    rw [← hP] at h
    filter_upwards [h, hfields] with ω hω hfield
    change B₀ ω lam .minus = B₀ ω lam .plus at hω
    have hequal : B ω lam .minus = B ω lam .plus := hfield.2 ▸ hω
    rintro ⟨s, x, t, y, hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) hequal)
  -- Intersect covariance and the shifted common readout event over the sampled times.
  have hGreen := ae_all_iff.mpr (fun t : T => green_shift_covariance_provider M (-(t.1 : ℝ)))
  have hRead := ae_all_iff.mpr (fun t : T =>
    (M.shiftPreserving (-(t.1 : ℝ))).quasiMeasurePreserving.ae
      (positive_time_borel_she_states_ae M))
  -- Choose a measurable full-measure event before specializing the Borel datum.
  have hLineEvent := model_line_ratios_one_event ι P M hP hrecall B hB
  have hCommon := hSign.and (hf.and (hGreen.and (hRead.and hLineEvent)))
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hCommon)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_zero_iff hNm.compl).mp ?_, ?_⟩
  · simpa only [compl_compl] using hNzero
  intro ω hω g hg
  have hGood := not_not.mp (fun hbad => hω (hNsub hbad))
  obtain ⟨hSignω, hAttractor, hGreenω, hReadω, hLine⟩ := hGood
  -- Apply `specialW` to the static Borel datum and take its line limit and spatial bound.
  have hStatic : AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg.1 hg.2.1).2 hg.2.2
  obtain ⟨hLimit, K, c, R, hK, hc, _, hBound⟩ := hLine lam (AppendixC.stationaryDatum g) hStatic
  obtain ⟨heq, hApprox⟩ := hLimit hSignω
  have hReadAt (t : PositiveSampledTime T) : ∃ u : State,
      is_positive_time_borel_she_state (M.green (M.noiseShift (-(t.1 : ℝ)) ω))
        ⟨(t.1 : ℝ), t.2.2⟩ g u :=
    hReadω ⟨t.1, t.2.1⟩ lam g hg ⟨(t.1 : ℝ), t.2.2⟩
  choose U hU using hReadAt
  refine ⟨U, hU, ?_⟩
  let r (t : PositiveSampledTime T) : AppendixC.NonpositiveTime :=
    ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩
  -- At every positive sample, translate both guarded integrals back to the line at time `-t`.
  have hRatio (t : PositiveSampledTime T) (x : ℝ) :
      is_line_source_ratio (M.green ω) (AppendixC.stationaryDatum g) (r t) 0 0 0 x
        ((U t).1.1 x) := by
    have ht : (0 : ℝ) < (t.1 : ℝ) := t.2.2
    have hr : (r t).1 < 0 := neg_neg_of_pos ht
    let ω' := M.noiseShift (-(t.1 : ℝ)) ω
    have hTransport (x v : ℝ)
        (hv : GreensCDRP.she_solution_value (M.green ω') 1 0 (t.1 : ℝ) x ht
          (fun y => (g y : ℝ)) v) :=
      borel_shifted_value_integral (M.green ω) (M.green ω') (t.1 : ℝ) x ht g (r t) hr
        (fun y => by
          simpa only [ω', r, AppendixC.green, zero_add, add_neg_cancel] using
            hGreenω ⟨t.1, t.2.1⟩ 0 y (t.1 : ℝ) x ht) v hv
    obtain ⟨d, hd, hnumer⟩ := hU t
    obtain ⟨n, hn, hu⟩ := hnumer x
    obtain ⟨hdGuard, hdValue⟩ := hTransport 0 d hd
    obtain ⟨hnGuard, hnValue⟩ := hTransport x n hn
    refine ⟨hr, hr, hnGuard, hdGuard, ?_⟩
    change (U t).1.1 x =
      (∫ y in Set.univ, AppendixC.green (M.green ω) (r t).1 y 0 x hr * (g y : ℝ)) /
      (∫ y in Set.univ, AppendixC.green (M.green ω) (r t).1 y 0 0 hr * (g y : ℝ))
    rw [hnValue, hdValue, hu]
  have hRatioEq (t : PositiveSampledTime T) (x v : ℝ)
      (hv : is_line_source_ratio (M.green ω) (AppendixC.stationaryDatum g) (r t) 0 0 0 x v) :
      (U t).1.1 x = v := by
    obtain ⟨_, _, _, _, hu⟩ := hRatio t x
    obtain ⟨_, _, _, _, hv⟩ := hv
    exact hu.trans hv.symm
  -- Positive durations tending to infinity send the sampled source times to minus infinity.
  have hDuration : Tendsto (fun t : PositiveSampledTime T => (t.1 : ℝ))
      (positiveSampledInfinity T) atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_comap
  have hSource : Tendsto (fun t => (r t).1) (positiveSampledInfinity T) atBot :=
    tendsto_neg_atTop_atBot.comp hDuration
  have hTarget (x : ℝ) :
      (f ω).1.1 x = Real.exp (unsignedBusemann (B ω) ⟨lam, heq⟩ ((0, 0), (0, x))) :=
    hAttractor.1 x
  -- Restrict the compact endpoint estimate in `eq:buslim2` to the sampled ratios.
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun t x => (U t).1.1 x) (f ω).1.1 (positiveSampledInfinity T) J := by
    obtain ⟨C, hC, hBall⟩ := hJ.isBounded.subset_closedBall_lt (0 : ℝ) 0
    refine Metric.tendstoUniformlyOn_iff.mpr fun eps heps => ?_
    obtain ⟨R', _, hNear⟩ := hApprox C eps hC heps
    filter_upwards [hSource.eventually (eventually_le_atBot R')] with t ht
    intro x hx
    have hxC : |x| ≤ C := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hBall hx
    have hBox : ((0, 0), (0, x)) ∈ ratioEndpointBox C :=
      ⟨by simpa only [abs_zero] using hC.le, by simpa only [abs_zero] using hC.le,
        by simpa only [abs_zero] using hC.le, hxC⟩
    obtain ⟨v, hv, hClose⟩ := hNear (r t) ht _ hBox
    simpa only [Real.dist_eq, hTarget x, hRatioEq t x v hv, abs_sub_comm] using hClose
  -- Transfer the eventual spatial bound to the same states and apply the state limit.
  have hMajorant : ∀ᶠ t in positiveSampledInfinity T, ∀ x,
      (U t).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hSource.eventually (eventually_le_atBot R)] with t ht
    intro x
    obtain ⟨v, hv, hle⟩ := hBound (r t) ht x
    rw [hRatioEq t x v hv]
    exact hle
  exact tendsto_state_of_guarded_line_ratios (M.green ω) (AppendixC.stationaryDatum g) r
    (positiveSampledInfinity T) U (f ω) (Eventually.of_forall hRatio) hUniform
    ⟨K, c, hK, hc, hMajorant⟩

end KPZErgodicity

end
