module

public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationTimeFilter
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZErgodicity

private noncomputable def tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

private theorem exists_tolerance_lt {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, tolerance k < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  refine ⟨k, ?_⟩
  rw [tolerance, div_lt_iff₀ (by positivity)]
  have h := mul_lt_mul_of_pos_right (show δ⁻¹ < (k : ℝ) + 1 by linarith) hδ
  rwa [inv_mul_cancel₀ hδ.ne', mul_comm ((k : ℝ) + 1) δ] at h

private noncomputable def greenCenter (t : AppendixC.PositiveReal) (x : ℝ) : ℝ :=
  -Real.log (Real.sqrt (2 * Real.pi * t.1)) - t.1 / 24 - x ^ 2 / (2 * t.1)

private def greenEnvelope (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ (t : AppendixC.PositiveReal) (x : ℝ),
    let center := greenCenter t x
    let err := tolerance k * (N + t.1 + |x|)
    Real.exp (center - err) ≤ G ⟨(0, x, t.1, 0), t.2⟩ ∧
      G ⟨(0, x, t.1, 0), t.2⟩ ≤ Real.exp (center + err)

private theorem measurableSet_greenEnvelope : MeasurableSet {G | greenEnvelope G} := by
  simp only [greenEnvelope, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
  refine isClosed_iInter fun t => isClosed_iInter fun x => ?_
  let q : GreensCDRP.strictTimeOrderedQuadruples := ⟨(0, x, t.1, 0), t.2⟩
  have heval : Continuous (fun G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) => G q) :=
    continuous_eval_const q
  exact (isClosed_le continuous_const heval).inter (isClosed_le heval continuous_const)

private theorem greenEnvelope_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G)
    (hGval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hGlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability) :
    ∀ᵐ γ ∂ν, greenEnvelope γ.1 := by
  let := M.isProbability
  -- Restore the heat factor before transferring the Green shape event.
  have hae : ∀ᵐ ω ∂M.probability, greenEnvelope (G ω) := by
    filter_upwards [green_shape_provider M.probability M.noise M.whiteNoise M.green M.rnField] with
      ω hω
    obtain ⟨hz, hshape⟩ := hω
    let z : PositiveGreenFunction := ⟨M.green ω, hz⟩
    intro k
    obtain ⟨K, _, hK⟩ := greenShapeLogError_le_coordinate_sum z (hshape 1 zero_lt_one)
      (tolerance k) (tolerance_pos k)
    obtain ⟨N, hN⟩ := exists_nat_gt K
    refine ⟨N, fun t x => ?_⟩
    let q : GreensCDRP.strictTimeOrderedQuadruples := ⟨(0, x, t.1, 0), t.2⟩
    have hq : G ω q = tiltedVelocityIntegrand z.1 0 0 t.1 0 t.2 x := by
      rw [hGval ω q]
      change AppendixC.green (M.green ω) 0 x t.1 0 t.2 = _
      simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one]
      rfl
    have hp : 0 < G ω q := by
      rw [hGval ω q]
      change 0 < GreensCDRP.heat (t.1 - 0) (0 - x) *
        GreensCDRP.normalizedGreen (M.green ω) 1 0 x t.1 0 t.2.le
      exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr t.2) _)
        (hz ⟨(0, x, t.1, 0), t.2.le⟩)
    have hlog : Real.log (G ω q) = greenCenter t x +
        greenShapeLogError z ⟨(0, x, t.1, 0), t.2.le⟩ := by
      rw [hq, log_tiltedVelocityIntegrand z 0 0 t.1 0 x t.2]
      simp only [sub_zero, zero_sub, neg_sq, zero_mul, add_zero, greenCenter]
      ring
    have he := hK 0 x t.1 0 t.2.le
    simp only [abs_zero, add_zero, abs_of_pos t.2] at he
    have he' : |Real.log (G ω q) - greenCenter t x| ≤
        tolerance k * ((N : ℝ) + t.1 + |x|) := by
      rw [hlog, add_sub_cancel_left]
      apply he.trans
      apply mul_le_mul_of_nonneg_left _ (tolerance_pos k).le
      linarith only [hN]
    have h := abs_le.mp he'
    exact ⟨(Real.le_log_iff_exp_le hp).mp (by linarith only [h.1]),
      (Real.log_le_iff_le_exp hp).mp (by linarith only [h.2])⟩
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_greenEnvelope).mp
  rw [hGlaw]
  exact (ae_map_iff hG.aemeasurable measurableSet_greenEnvelope).mpr hae

private def profileSideEnvelope (f : ℝ → ℝ) (s lam : ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ,
    abs (Real.log (f (s * |(q : ℝ)|)) - lam * |(q : ℝ)|) ≤ tolerance k * |(q : ℝ)| + N

private theorem measurableSet_profileSideEnvelope (s lam : ℝ) :
    MeasurableSet {f : ℝ → ℝ | profileSideEnvelope f s lam} := by
  simp only [profileSideEnvelope, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun q => measurableSet_le ?_ measurable_const
  exact ((Real.measurable_log.comp (measurable_pi_apply _)).sub measurable_const).abs

private theorem profileSideEnvelope_of_tail
    (f : ℝ → ℝ) (s lam : ℝ) (hf : Continuous fun x => Real.log (f (s * x)))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |Real.log (f (s * x)) - lam * x| ≤ ε * x) :
    profileSideEnvelope f s lam := by
  -- Use the slope limit in the tail and a compact bound near zero.
  intro k
  obtain ⟨A, hA⟩ := eventually_atTop.mp (htail _ (tolerance_pos k))
  have hcont : Continuous fun x => |Real.log (f (s * x)) - lam * x| :=
    (hf.sub (by fun_prop)).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) A) hcont.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun q => ?_⟩
  by_cases hq : A ≤ |(q : ℝ)|
  · exact (hA _ hq).trans (le_add_of_nonneg_right (Nat.cast_nonneg N))
  · have hmem : |(q : ℝ)| ∈ Icc (0 : ℝ) A := ⟨abs_nonneg _, le_of_not_ge hq⟩
    exact (hB (mem_image_of_mem _ hmem)).trans
      (hN.le.trans (le_add_of_nonneg_left (mul_nonneg (tolerance_pos k).le (abs_nonneg _))))

private theorem profileSideEnvelope_right (f : AppendixCExtension.State) (lam : ℝ)
    (h : has_stationary_right_slope f (lam : EReal)) : profileSideEnvelope f.1.1 1 lam := by
  have hlog : Continuous fun x => Real.log (f.1.1 ((1 : ℝ) * x)) :=
    (f.1.2.1.comp (by fun_prop)).log (fun x => (f.1.2.2.1 (1 * x)).ne')
  refine profileSideEnvelope_of_tail _ _ _ hlog fun ε hε => ?_
  have hh := (Metric.tendsto_nhds.mp (EReal.tendsto_coe.mp h)) ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventually_comap.mp hh)
  refine eventually_atTop.mpr ⟨max A 1, fun x hx => ?_⟩
  have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_right A 1).trans hx)
  have he := hA x ((le_max_left A 1).trans hx) ⟨x, hxpos.ne'⟩ rfl
  change dist (Real.log (f.1.1 x) / x) lam < ε at he
  rw [Real.dist_eq, div_sub' hxpos.ne', abs_div, abs_of_pos hxpos] at he
  simpa only [one_mul, mul_comm x lam] using ((div_lt_iff₀ hxpos).mp he).le

private theorem profileSideEnvelope_left (f : AppendixCExtension.State) (lam : ℝ)
    (h : has_stationary_left_slope f ((-lam : ℝ) : EReal)) :
    profileSideEnvelope f.1.1 (-1) lam := by
  have hlog : Continuous fun x => Real.log (f.1.1 ((-1 : ℝ) * x)) :=
    (f.1.2.1.comp (by fun_prop)).log (fun x => (f.1.2.2.1 (-1 * x)).ne')
  refine profileSideEnvelope_of_tail _ _ _ hlog fun ε hε => ?_
  have hh := (Metric.tendsto_nhds.mp (EReal.tendsto_coe.mp h)) ε hε
  obtain ⟨A, hA⟩ := eventually_atBot.mp (eventually_comap.mp hh)
  refine eventually_atTop.mpr ⟨max (-A) 1, fun x hx => ?_⟩
  have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_right (-A) 1).trans hx)
  have hAx : -x ≤ A := neg_le.mp ((le_max_left (-A) 1).trans hx)
  have he := hA (-x) hAx ⟨-x, neg_ne_zero.mpr hxpos.ne'⟩ rfl
  change dist (Real.log (f.1.1 (-x)) / -x) (-lam) < ε at he
  rw [Real.dist_eq, div_neg, show -(Real.log (f.1.1 (-x)) / x) - -lam =
    -(Real.log (f.1.1 (-x)) / x - lam) by ring, abs_neg, div_sub' hxpos.ne',
    abs_div, abs_of_pos hxpos] at he
  simpa only [neg_one_mul, mul_comm x lam] using ((div_lt_iff₀ hxpos).mp he).le

private theorem measurable_state_profile : Measurable (fun f : AppendixCExtension.State => f.1.1) :=
  measurable_pi_iff.mpr fun x => AppendixCExtension.continuous_profile_value_provider.measurable.comp
    (continuous_subtype_val.measurable.prodMk (measurable_const (a := x)))

private theorem ae_profileSideEnvelope_of_measure_one
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    {p : AppendixCExtension.State → Prop} (hp : P {f | p f} = 1)
    (s lam : ℝ) (h : ∀ f, p f → profileSideEnvelope f.1.1 s lam) :
    ∀ᵐ f ∂P, profileSideEnvelope f.1.1 s lam := by
  apply (mem_ae_iff_prob_eq_one
    ((measurableSet_profileSideEnvelope s lam).preimage measurable_state_profile)).mpr
  exact le_antisymm prob_le_one (hp ▸ measure_mono (fun f hf => h f hf))

private theorem profileSideEnvelope_real
    {f : ℝ → ℝ} {s lam : ℝ} (hf : profileSideEnvelope f s lam)
    (hcont : Continuous fun x => Real.log (f (s * x))) (k : ℕ) :
    ∃ N : ℕ, ∀ x : ℝ, 0 ≤ x →
      |Real.log (f (s * x)) - lam * x| ≤ tolerance k * x + N := by
  obtain ⟨N, hN⟩ := hf k
  refine ⟨N, fun x hx => ?_⟩
  have hclosed : IsClosed {y : ℝ | abs (Real.log (f (s * |y|)) - lam * |y|) ≤
      tolerance k * |y| + N} :=
    isClosed_le ((hcont.comp continuous_abs).sub (by fun_prop)).abs (by fun_prop)
  have hall : abs (Real.log (f (s * |x|)) - lam * |x|) ≤ tolerance k * |x| + N :=
    isClosed_property Rat.isDenseEmbedding_coe_real.dense hclosed hN x
  simpa only [abs_of_nonneg hx] using hall

/-- The deterministic right limit in la-pm fixes the finite slope used in Qb-LDP1. -/
theorem deterministic_finite_right_slope_unique
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P] (lam lam' : ℝ)
    (h : P {f | has_stationary_right_slope f (lam : EReal)} = 1)
    (h' : P {f | has_stationary_right_slope f (lam' : EReal)} = 1) :
    lam = lam' := by
  have ha := ae_profileSideEnvelope_of_measure_one P h 1 lam
    (fun f => profileSideEnvelope_right f lam)
  have ha' := ae_profileSideEnvelope_of_measure_one P h' 1 lam'
    (fun f => profileSideEnvelope_right f lam')
  obtain ⟨f, hf, hf'⟩ := (ha.and ha').exists
  by_contra hne
  have hd : 0 < |lam - lam'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_tolerance_lt (show 0 < |lam - lam'| / 4 by positivity)
  obtain ⟨N, hN⟩ := hf k
  obtain ⟨N', hN'⟩ := hf' k
  obtain ⟨n, hn⟩ := exists_nat_gt (((N : ℝ) + N') / (|lam - lam'| / 2) + 1)
  have hnpos : 0 < (n : ℝ) := by
    have hbase : 0 ≤ ((N : ℝ) + N') / (|lam - lam'| / 2) := by positivity
    linarith only [hn, hbase]
  have h1 := hN (n : ℚ)
  have h2 := hN' (n : ℚ)
  simp only [Rat.cast_natCast, abs_of_nonneg hnpos.le, one_mul] at h1 h2
  let z := Real.log (f.1.1 n)
  have htri : |lam - lam'| * (n : ℝ) ≤ |z - lam * n| + |z - lam' * n| := by
    calc
      _ = |(lam - lam') * (n : ℝ)| := by rw [abs_mul, abs_of_nonneg hnpos.le]
      _ = |(z - lam' * n) - (z - lam * n)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [sub_zero, zero_sub, abs_neg, add_comm] using
          abs_sub_le (z - lam' * n) 0 (z - lam * n)
  have hsmall := mul_lt_mul_of_pos_right hk hnpos
  have hbig : (N : ℝ) + N' < (n : ℝ) * (|lam - lam'| / 2) :=
    (div_lt_iff₀ (by positivity)).mp (by linarith only [hn])
  dsimp only [z] at htri
  linarith only [h1, h2, htri, hsmall, hbig]

private theorem profileEnvelope_at_zero_ae
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma)
    (hprofile : Measure.map (fun γ => genericProfile γ 0) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (lam : ℝ) (hsl : is_deterministic_extended_slopes P ((-lam : ℝ) : EReal) (lam : EReal)) :
    ∀ᵐ γ ∂ν, profileSideEnvelope (genericProfile γ 0) 1 lam ∧
      profileSideEnvelope (genericProfile γ 0) (-1) lam := by
  have hγ : Measurable (fun γ => genericProfile γ 0) :=
    measurable_pi_iff.mpr fun x => Real.measurable_exp.comp
      ((ContinuousMap.measurable_eval (0, 0, 0, x)).comp measurable_snd)
  have hs := (measurableSet_profileSideEnvelope 1 lam).inter
    (measurableSet_profileSideEnvelope (-1) lam)
  -- Pull both slopes back through the time-zero profile law.
  apply (ae_map_iff hγ.aemeasurable hs).mp
  rw [hprofile]
  exact (ae_map_iff measurable_state_profile.aemeasurable hs).mpr
    ((ae_profileSideEnvelope_of_measure_one P hsl.1 1 lam
        (fun f => profileSideEnvelope_right f lam)).and
      (ae_profileSideEnvelope_of_measure_one P hsl.2 (-1) lam
        (fun f => profileSideEnvelope_left f lam)))

private theorem eventually_time_ge (A : ℝ) :
    ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter, A ≤ t.1 :=
  (tendsto_comap : Tendsto (fun t : AppendixC.PositiveReal => t.1)
    genericDeviationTimeFilter atTop).eventually (eventually_ge_atTop A)

/-- The Green shape result thm:Z-cont and deterministic slopes la-pm give the
bounded-velocity logarithmic recovery-weight estimate used in Qb-LDP1. -/
theorem generic_deviation_weight_ae_of_marginals
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G)
    (hGval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hGlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability)
    (hprofile : Measure.map (fun γ => genericProfile γ 0) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (lam : ℝ) (hsl : is_deterministic_extended_slopes P ((-lam : ℝ) : EReal) (lam : EReal)) :
    ∀ᵐ γ ∂ν, ∀ C η : ℝ, 0 ≤ C → 0 < η →
      ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
        ∀ v : ℝ, |v| ≤ C →
          |Real.log (genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) -
            (-Real.log (Real.sqrt (2 * Real.pi * t.1)) - t.1 / 24 +
              t.1 * (lam ^ 2 / 2 - (|v| - lam) ^ 2 / 2))| ≤ η * t.1 := by
  filter_upwards [greenEnvelope_ae M ν G hG hGval hGlaw,
    profileEnvelope_at_zero_ae P ν hprofile lam hsl] with γ hg hp
  intro C η hC hη
  obtain ⟨k, hk⟩ := exists_tolerance_lt
    (show 0 < η / (4 * (2 + C)) by positivity)
  obtain ⟨NG, hNG⟩ := hg k
  have hcont (s : ℝ) : Continuous fun x => Real.log (genericProfile γ 0 (s * x)) := by
    simp only [genericProfile, Real.log_exp, genericCocycle]
    exact γ.2.continuous.comp (by fun_prop)
  obtain ⟨Np, hNp⟩ := profileSideEnvelope_real hp.1 (hcont 1) k
  obtain ⟨Nm, hNm⟩ := profileSideEnvelope_real hp.2 (hcont (-1)) k
  -- Absorb the additive errors uniformly on the bounded velocity window.
  filter_upwards [eventually_time_ge (NG : ℝ),
    eventually_time_ge ((Np : ℝ) / (η / 4)),
    eventually_time_ge ((Nm : ℝ) / (η / 4))] with t htG htp htm v hv
  let q : GreensCDRP.strictTimeOrderedQuadruples := ⟨(0, t.1 * v, t.1, 0), t.2⟩
  have hgreen := hNG t (t.1 * v)
  have hpos : 0 < γ.1 q := (Real.exp_pos _).trans_le hgreen.1
  have hGerr : |Real.log (γ.1 q) - greenCenter t (t.1 * v)| ≤ η / 4 * t.1 := by
    have hb : |Real.log (γ.1 q) - greenCenter t (t.1 * v)| ≤
        tolerance k * ((NG : ℝ) + t.1 + |t.1 * v|) :=
      abs_le.mpr ⟨
        by have h := (Real.le_log_iff_exp_le hpos).mpr hgreen.1; linarith only [h],
        by have h := (Real.log_le_iff_le_exp hpos).mpr hgreen.2; linarith only [h]⟩
    apply hb.trans
    rw [abs_mul, abs_of_pos t.2]
    have ha := mul_le_mul_of_nonneg_left hv t.2.le
    have hsum : (NG : ℝ) + t.1 + t.1 * |v| ≤ (2 + C) * t.1 := by
      linarith only [htG, ha]
    have htol := (lt_div_iff₀ (show 0 < 4 * (2 + C) by positivity)).mp hk
    calc
      _ ≤ tolerance k * ((2 + C) * t.1) :=
        mul_le_mul_of_nonneg_left hsum (tolerance_pos k).le
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ t.2.le
        linarith only [htol]
  have hPerr : |genericCocycle γ 0 0 0 (t.1 * v) - lam * (t.1 * |v|)| ≤ η / 2 * t.1 := by
    have hd : tolerance k * C ≤ η / 4 := by
      have htol := (lt_div_iff₀ (show 0 < 4 * (2 + C) by positivity)).mp hk
      have hδ := tolerance_pos k
      linarith only [htol, hδ]
    have hm : tolerance k * (t.1 * |v|) ≤ η / 4 * t.1 := by
      rw [mul_left_comm]
      simpa only [mul_comm t.1 (η / 4)] using
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hv (tolerance_pos k).le).trans hd) t.2.le
    by_cases hvs : 0 ≤ v
    · have hs := hNp (t.1 * |v|) (mul_nonneg t.2.le (abs_nonneg _))
      rw [one_mul, abs_of_nonneg hvs] at hs
      simp only [genericProfile, Real.log_exp] at hs
      have hN := (div_le_iff₀ (by positivity : 0 < η / 4)).mp htp
      rw [abs_of_nonneg hvs] at hm ⊢
      linarith only [hs, hm, hN]
    · have hvn := le_of_not_ge hvs
      have hs := hNm (t.1 * |v|) (mul_nonneg t.2.le (abs_nonneg _))
      rw [neg_one_mul, abs_of_nonpos hvn, mul_neg, neg_neg] at hs
      rw [abs_of_nonpos hvn, mul_neg] at hm ⊢
      simp only [genericProfile, Real.log_exp] at hs
      have hN := (div_le_iff₀ (by positivity : 0 < η / 4)).mp htm
      linarith only [hs, hm, hN]
  -- Add the two errors and complete the square about the saddles.
  have heq : Real.log (genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) -
      (-Real.log (Real.sqrt (2 * Real.pi * t.1)) - t.1 / 24 +
        t.1 * (lam ^ 2 / 2 - (|v| - lam) ^ 2 / 2)) =
      (Real.log (γ.1 q) - greenCenter t (t.1 * v)) +
        (genericCocycle γ 0 0 0 (t.1 * v) - lam * (t.1 * |v|)) := by
    unfold genericRecoveryIntegrand
    change Real.log (γ.1 q * Real.exp _) - _ = _
    rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    unfold greenCenter
    rw [mul_pow, ← sq_abs v]
    field_simp [t.2.ne']; ring
  rw [heq]
  exact (abs_add_le ..).trans ((add_le_add hGerr hPerr).trans (by
    have h := mul_nonneg hη.le t.2.le
    linarith only [h]))

end KPZErgodicity
end
