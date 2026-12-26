module

public import KPZErgodicity.Frozen.Main.Synchronization.StateHasSlopeGrowth
public import KPZErgodicity.Frozen.Main.Synchronization.SampledInitialDataClass
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import KPZErgodicity.Main.Data.StaticSufficiency
public import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
public import Mathlib.Topology.Instances.Rat

@[expose] public section

/-! Common spatial estimates for the moving profiles in `cor:1f1s` (KM-E8/KE20). -/

namespace KPZErgodicity

open MeasureTheory Set Filter AppendixC AppendixCExtension
open scoped ENNReal NNReal Topology

noncomputable section

private def logState (u : State) (x : ℝ) : ℝ := Real.log (u.1.1 x)

private theorem continuous_state_value : Continuous (fun p : State × ℝ => p.1.1.1 p.2) :=
  continuous_profile_value_provider.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

private theorem continuous_logState (u : State) : Continuous (logState u) :=
  u.1.2.1.log (fun x => (u.1.2.2.1 x).ne')

private theorem measurable_positiveProfile (u : State) : Measurable (positiveProfile u.1) :=
  u.1.2.1.measurable.subtype_mk

private theorem compact_logState_upper (u : State) : locally_bounded_above_log
    (positiveProfile u.1) := by
  intro K hK
  obtain ⟨M, hM⟩ := (hK.image (continuous_logState u)).bddAbove
  exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩

private theorem state_core (u : State) :
    IntegrableOn u.1.1 (Icc (-1 : ℝ) 1) volume ∧
      0 < ∫ x in Icc (-1 : ℝ) 1, u.1.1 x :=
  static_positive_finite_core (positiveProfile u.1)
    (measurable_positiveProfile u) (compact_logState_upper u) 1 zero_lt_one

private theorem normalize_state (u : State) : normalize u.1 = u := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change u.1.1 x / u.1.1 0 = u.1.1 x
  rw [u.2, div_one]

private def tolerance (k : ℕ) : ℝ := 1 / (k + 1)

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

private def orientation (lam : ℝ) : ℝ := if lam < 0 then -1 else 1

private theorem orientation_abs (lam : ℝ) : |orientation lam| = 1 := by
  unfold orientation
  split <;> norm_num

private theorem orientation_mul_orientation (lam : ℝ) : orientation lam * orientation lam = 1 := by
  unfold orientation
  split <;> norm_num

private theorem slope_eq_orientation_mul (lam : ℝ) : lam = orientation lam * |lam| := by
  by_cases h : lam < 0
  · simp [orientation, h, abs_of_neg h]
  · simp [orientation, h, abs_of_nonneg (le_of_not_gt h)]

private def spatialTests (lam : ℝ) (k m : ℕ) : Set State :=
  {u | (∀ x : ℝ, |x| < (k : ℝ) + 1 → logState u x ≤ m) ∧
    if lam = 0 then
      (∀ x : ℝ, (m : ℝ) < |x| → logState u x ≤ tolerance k * |x|) ∧
      IntegrableOn u.1.1 (Icc (-1 : ℝ) 1) volume ∧
      ENNReal.ofReal (tolerance m) ≤
        ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (u.1.1 x)
    else
      (∀ x : ℝ, (m : ℝ) < x →
        |logState u (orientation lam * x) - |lam| * x| ≤ tolerance k * x) ∧
      (∀ x : ℝ, x < -(m : ℝ) →
        logState u (orientation lam * x) ≤ (|lam| - tolerance m) * (-x))}

private theorem measurable_spatial_inequality (A : Set ℝ) (hA : IsOpen A)
    (f : State → ℝ → ℝ) (H : ℝ → ℝ)
    (hf : ∀ u, Continuous (f u)) (hH : Continuous H)
    (hq : ∀ q : ℚ, Measurable (fun u => f u q)) :
    MeasurableSet {u | ∀ x ∈ A, f u x ≤ H x} := by
  -- An open violation contains a rational point.
  have heq : {u | ∀ x ∈ A, f u x ≤ H x} =
      ⋂ q : {q : ℚ // (q : ℝ) ∈ A}, {u : State | f u (q.1 : ℝ) ≤ H q.1} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h q => h q.1 q.2, ?_⟩
    intro h x hx
    by_contra hn
    have ho : IsOpen (A ∩ {y | H y < f u y}) := hA.inter (isOpen_lt hH (hf u))
    obtain ⟨_, ⟨hq', hlt⟩, q, rfl⟩ :=
      Rat.denseRange_cast.inter_open_nonempty _ ho ⟨x, hx, lt_of_not_ge hn⟩
    exact (not_lt_of_ge (h ⟨q, hq'⟩)) hlt
  rw [heq]
  exact MeasurableSet.iInter fun q => measurableSet_le (hq q.1) measurable_const

private theorem measurable_logState_eval (x : ℝ) : Measurable (fun u : State => logState u x) :=
  (continuous_state_value.comp (continuous_id.prodMk continuous_const)).measurable.log

private theorem measurable_spatialTests (lam : ℝ) (k m : ℕ) :
    MeasurableSet (spatialTests lam k m) := by
  -- Test compact and tail bounds at rational points and test the core mass by Tonelli.
  have hc : MeasurableSet {u : State | ∀ x : ℝ, |x| < (k : ℝ) + 1 → logState u x ≤ m} :=
    measurable_spatial_inequality _ (isOpen_lt continuous_abs continuous_const)
      logState _ continuous_logState continuous_const (fun q => measurable_logState_eval q)
  unfold spatialTests
  by_cases h : lam = 0
  · simp only [h, ↓reduceIte]
    apply hc.inter
    refine (measurable_spatial_inequality _ (isOpen_lt continuous_const continuous_abs)
      logState _ continuous_logState (continuous_const.mul continuous_abs)
      (fun q => measurable_logState_eval q)).inter ?_
    have hcore : {u : State | IntegrableOn u.1.1 (Icc (-1 : ℝ) 1) volume} = univ :=
      eq_univ_of_forall (fun u => (state_core u).1)
    have hi : MeasurableSet {u : State | IntegrableOn u.1.1 (Icc (-1 : ℝ) 1) volume} :=
      hcore ▸ MeasurableSet.univ
    refine hi.inter ?_
    exact measurableSet_le measurable_const
      (continuous_state_value.measurable.ennreal_ofReal.lintegral_prod_right'
        (ν := volume.restrict (Icc (-1 : ℝ) 1)))
  · simp only [h, ↓reduceIte]
    apply hc.inter
    have hlin : Continuous (fun x : ℝ => orientation lam * x) := continuous_const.mul continuous_id
    refine (measurable_spatial_inequality _ isOpen_Ioi
      (fun u x => |logState u (orientation lam * x) - |lam| * x|) _
      (fun u => (((continuous_logState u).comp hlin).sub
        (continuous_const.mul continuous_id)).abs) (continuous_const.mul continuous_id)
      (fun q => continuous_abs.measurable.comp ((measurable_logState_eval (orientation lam * q)).sub measurable_const))).inter ?_
    exact measurable_spatial_inequality _ isOpen_Iio _ _
      (fun u => (continuous_logState u).comp hlin) (continuous_const.mul continuous_neg)
      (fun q => measurable_logState_eval (orientation lam * q))

private theorem spatialTests_mono (lam : ℝ) (k : ℕ) :
    Monotone (spatialTests lam k) := by
  intro m n hmn u hu
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ht : tolerance n ≤ tolerance m := by
    unfold tolerance
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hmn' 1)
  obtain ⟨hc, hs⟩ := hu
  refine ⟨fun x hx => (hc x hx).trans hmn', ?_⟩
  by_cases hz : lam = 0 <;> simp only [hz, ↓reduceIte] at hs ⊢
  · exact ⟨fun x hx => hs.1 x (hmn'.trans_lt hx),
      hs.2.1, (ENNReal.ofReal_le_ofReal ht).trans hs.2.2⟩
  · refine ⟨fun x hx => hs.1 x (hmn'.trans_lt hx), fun x hx => ?_⟩
    have hx' := hx.trans_le (neg_le_neg hmn')
    exact (hs.2 x hx').trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left ht _) (by linarith : 0 ≤ -x))

private theorem opposite_tail_threshold (g : ℝ → PositiveReal) (L : ℝ)
    (h : limsup (fun x : NegativeReal =>
      ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity < (L : EReal)) :
    ∃ b R : ℝ, b < L ∧ ∀ x : ℝ, x < 0 → x ≤ R → Real.log (g x : ℝ) ≤ b * (-x) := by
  -- Use a strict intermediate slope as in the static opposite-tail estimate.
  obtain ⟨b, hb, hbL⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨R, hR⟩ := eventually_atBot.mp (eventually_comap.mp (eventually_lt_of_limsup_lt hb))
  refine ⟨b, R, EReal.coe_lt_coe_iff.mp hbL, fun x hx hxR => ?_⟩
  have hbx := EReal.coe_lt_coe_iff.mp (hR x hxR ⟨x, hx⟩ rfl)
  rw [abs_of_neg hx] at hbx
  exact ((div_lt_iff₀ (neg_pos.mpr hx)).mp hbx).le

private theorem spatialTests_exhaust (lam : ℝ) (u : State)
    (hu : state_has_slope_growth u lam) (k : ℕ) : ∃ m, u ∈ spatialTests lam k m := by
  have hg := hu u.1 (normalize_state u)
  obtain ⟨C, hC⟩ := compact_logState_upper u (Icc (-(k : ℝ) - 1) (k + 1)) isCompact_Icc
  have hc (m : ℕ) (hm : C ≤ m) (x : ℝ) (hx : |x| < (k : ℝ) + 1) :
      logState u x ≤ m := by
    have hx' := abs_lt.mp hx
    exact (hC x ⟨by linarith only [hx'.1], hx'.2.le⟩).trans hm
  by_cases hzero : lam = 0
  · -- G3 supplies a two-sided cutoff and continuity supplies positive compact mass.
    have htail := eventually_lt_of_limsup_lt
      ((hg.2.2 hzero).trans_lt (EReal.coe_pos.mpr (tolerance_pos k)))
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp htail)
    obtain ⟨hi, hp⟩ := state_core u
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hp
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max C R) (j : ℝ))
    have hjm : j ≤ m := by exact_mod_cast (le_max_right (max C R) (j : ℝ)).trans hm
    have ht : tolerance m ≤ tolerance j :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjm)
    refine ⟨m, hc m ((le_max_left C R).trans ((le_max_left _ _).trans hm)), ?_⟩
    simp only [hzero, ↓reduceIte]
    refine ⟨?_, hi, ?_⟩
    · intro x hx
      have hxp : 0 < |x| := (Nat.cast_nonneg m).trans_lt hx
      have h := EReal.coe_lt_coe_iff.mp
        (hR |x| ((le_max_right C R).trans ((le_max_left _ _).trans (hm.trans hx.le)))
          ⟨x, abs_pos.mp hxp⟩ rfl)
      exact ((div_lt_iff₀ hxp).mp h).le
    · rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun x => (u.1.2.2.1 x).le))]
      exact ENNReal.ofReal_le_ofReal (ht.trans hj.le)
  · -- Reflect G2 to G1, then choose the two tail cutoffs and the strict margin.
    let g : ℝ → PositiveReal := fun x => positiveProfile u.1 (orientation lam * x)
    have h : g1 g |lam| := by
      rcases lt_or_gt_of_ne hzero with hn | hp
      · simpa only [g, orientation, ite_eq_left hn, neg_one_mul, abs_of_neg hn] using
          (g1_reflection_iff_g2 (positiveProfile u.1) lam hn).mpr (hg.2.1 hn)
      · simpa only [g, orientation, ite_eq_right hp.not_gt, one_mul, abs_of_pos hp] using hg.1 hp
    obtain ⟨R, _, hR⟩ := static_right_tail g |lam| h.2 (tolerance k) (tolerance_pos k)
    obtain ⟨b, S, hb, hS⟩ := opposite_tail_threshold g |lam| h.1
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max C R) (max (-S) (j : ℝ)))
    change tolerance j < |lam| - b at hj
    have hjm : j ≤ m := by
      exact_mod_cast (le_max_right (-S) (j : ℝ)).trans
        ((le_max_right (max C R) _).trans hm)
    have ht : tolerance m ≤ tolerance j :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjm)
    refine ⟨m, hc m ((le_max_left C R).trans ((le_max_left _ _).trans hm)), ?_⟩
    simp only [hzero, ↓reduceIte]
    refine ⟨fun x hx => hR x ((le_max_right C R).trans ((le_max_left _ _).trans
      (hm.trans hx.le))), fun x hx => ?_⟩
    have hx0 : x < 0 := hx.trans_le (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hxS : x ≤ S := by
      have hSm : -S ≤ m := (le_max_left (-S) (j : ℝ)).trans ((le_max_right _ _).trans hm)
      linarith only [hx, hSm]
    exact (hS x hx0 hxS).trans (mul_le_mul_of_nonneg_right
      (by linarith only [ht, hj] : b ≤ |lam| - tolerance m) (neg_nonneg.mpr hx0.le))

private theorem retain_spatialTests {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → State) (hg : Measurable g)
    (lam : ℝ) (hs : ∀ᵐ ω ∂μ, state_has_slope_growth (g ω) lam)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ m : ℕ → ℕ, μ (g ⁻¹' (⋂ k, spatialTests lam k (m k)))ᶜ ≤ η := by
  -- Spend a summable share of the probability loss at each tolerance.
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' ℕ
  have hchoose (k : ℕ) : ∃ m, μ (g ⁻¹' spatialTests lam k m)ᶜ ≤ e k := by
    let A : ℕ → Set Ω := fun m => (g ⁻¹' spatialTests lam k m)ᶜ
    have hA : Antitone A := fun i j hij =>
      compl_subset_compl.mpr (preimage_mono (spatialTests_mono lam k hij))
    have hn : μ (⋂ m, A m) = 0 := by
      have hae : ∀ᵐ ω ∂μ, ω ∉ ⋂ m, A m := hs.mono fun ω hw => by
        obtain ⟨m, hm⟩ := spatialTests_exhaust lam (g ω) hw k
        exact fun hw' => mem_iInter.mp hw' m hm
      simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae
    have ht : Tendsto (fun m => μ (A m)) atTop (𝓝 0) := by
      rw [← hn]
      exact tendsto_measure_iInter_atTop
        (fun m => ((measurable_spatialTests lam k m).preimage hg).compl.nullMeasurableSet)
        hA ⟨0, measure_ne_top _ _⟩
    obtain ⟨m, hm⟩ := ((tendsto_order.mp ht).2 (e k) (he k)).exists
    exact ⟨m, hm.le⟩
  choose m hm using hchoose
  refine ⟨m, ?_⟩
  rw [preimage_iInter, compl_iInter]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hm).trans hsum.le)

private theorem eventually_large_time (R : ℝ) :
    ∀ᶠ r : NegativeReal in negativeInfinity, R ≤ |(r : ℝ)| := by
  have h := (show Tendsto (fun r : NegativeReal => (r : ℝ)) negativeInfinity atBot
    from tendsto_comap).eventually (eventually_le_atBot (-R))
  filter_upwards [h] with r hr
  rw [abs_of_neg r.property]
  exact le_neg_of_le_neg hr

private theorem moving_normalized_upper (f : InitialDatum) (ν : ℝ)
    (D : NegativeReal → ℝ → Prop)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ r x, D r x →
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) - ν * x ≤ M + ε * |x|) :
    limsup (fun r : NegativeReal => ⨆ (x : ℝ) (_ : D r x),
      (((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - ν * x) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0 := by
  -- Absorb the uniform compact bound into the time denominator.
  apply (limsup_le_iff').mpr
  intro y hy
  obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
  have hε' : 0 < ε := EReal.coe_pos.mp hε
  obtain ⟨M, _, hM⟩ := hb ε hε'
  filter_upwards [eventually_large_time (M / ε)] with r hr
  refine (iSup_le fun x => iSup_le fun hx => EReal.coe_le_coe ?_).trans hεy.le
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg
    (abs_pos.mpr r.property.ne) (abs_nonneg x))).mpr
  have hMr := (div_le_iff₀ hε').mp hr
  linarith only [hM r x hx, hMr]

private theorem moving_cone_lower (f : InitialDatum) (lam δ : ℝ) (hδ : 0 < δ)
    (hδl : δ < |lam|)
    (ht : ∀ k : ℕ, ∃ R : ℝ, ∀ r : NegativeReal, ∀ x : ℝ,
      R < orientation lam * x →
        |Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x| ≤
          tolerance k * (orientation lam * x)) :
    w1 f lam δ := by
  -- The cone lies in the oriented growing ray for all sufficiently remote times.
  unfold w1
  apply (le_liminf_iff').mpr
  intro y hy
  obtain ⟨b, hyb, hb⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hb' : b < 0 := EReal.coe_lt_coe_iff.mp hb
  have hsum : 0 < |lam| + δ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hb') hsum)
  change tolerance k < -b / (|lam| + δ) at hk
  have hkb : tolerance k * (|lam| + δ) < -b := (lt_div_iff₀ hsum).mp hk
  obtain ⟨R, hR⟩ := ht k
  filter_upwards [eventually_large_time ((R + 1) / (|lam| - δ))] with r hr
  have hRr := (div_le_iff₀ (sub_pos.mpr hδl)).mp hr
  have hlo : ((b * |(r : ℝ)| : ℝ) : EReal) ≤
      ⨅ (x : ℝ) (_ : |x / (r : ℝ) + lam| ≤ δ),
        ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x : ℝ) : EReal) := by
    refine le_iInf fun x => le_iInf fun hx => EReal.coe_le_coe ?_
    have hcone : |orientation lam * x / (r : ℝ) + (|lam|)| ≤ δ := by
      have hs : orientation lam * lam = |lam| := by
        calc
          orientation lam * lam = orientation lam * (orientation lam * |lam|) :=
            congrArg (orientation lam * ·) (slope_eq_orientation_mul lam)
          _ = |lam| := by rw [← mul_assoc, orientation_mul_orientation, one_mul]
      rw [← hs, mul_div_assoc, ← mul_add, abs_mul, orientation_abs, one_mul]
      exact hx
    have hxlo : (|lam| - δ) * |(r : ℝ)| ≤ orientation lam * x := by
      have hh := (div_le_iff_of_neg r.property).mp
        (show orientation lam * x / (r : ℝ) ≤ δ - |lam| by linarith only [(abs_le.mp hcone).2])
      rw [abs_of_neg r.property]
      linarith only [hh]
    have hxhi : orientation lam * x ≤ (|lam| + δ) * |(r : ℝ)| := by
      have hh := (le_div_iff_of_neg r.property).mp
        (show -δ - |lam| ≤ orientation lam * x / (r : ℝ) by linarith only [(abs_le.mp hcone).1])
      rw [abs_of_neg r.property]
      linarith only [hh]
    have htail := (abs_le.mp (hR r x (by linarith only [hRr, hxlo]))).1
    have hsmall := mul_le_mul_of_nonneg_left hxhi (tolerance_pos k).le
    have hrate := mul_le_mul_of_nonneg_right hkb.le (abs_nonneg (r : ℝ))
    rw [← mul_assoc] at hsmall
    linarith only [htail, hsmall, hrate]
  have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : EReal) ≤
      ((|(r : ℝ)|⁻¹ : ℝ) : EReal) from EReal.coe_nonneg.mpr (by positivity))
  have heq : |(r : ℝ)|⁻¹ * (b * |(r : ℝ)|) = b := by
    field_simp [r.property.ne]
  exact hyb.le.trans (by simpa only [← EReal.coe_mul, heq] using hmul)

private theorem moving_zero_core (U : NonpositiveTime → State) (m : ℕ)
    (hcore : ∀ r, U r ∈ spatialTests 0 0 m) :
    w_zero_core (fun r => positiveProfile (U r).1) 1 := by
  -- Each core is integrable and its common positive mass bound gives the lower limit.
  have hzero (r : NonpositiveTime) := (hcore r).2
  simp only at hzero
  have hmass (r : NonpositiveTime) := (hzero r).2
  refine ⟨Eventually.of_forall (fun r => ?_), ?_⟩
  · let u := U ⟨r, r.property.le⟩
    have hi := (hmass ⟨r, r.property.le⟩).1
    refine ⟨hi, ?_⟩
    change (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (u.1.1 x)) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun x => (u.1.2.2.1 x).le))]
    exact ENNReal.ofReal_lt_top
  · apply (le_liminf_iff').mpr
    intro y hy
    have ht : Tendsto (fun r : NegativeReal =>
        |(r : ℝ)|⁻¹ * Real.log (tolerance m)) negativeInfinity (𝓝 0) := by
      have ha : Tendsto (fun r : NegativeReal => |(r : ℝ)|) negativeInfinity atTop :=
        tendsto_abs_atBot_atTop.comp tendsto_comap
      simpa only [Pi.inv_apply, zero_mul] using ha.inv_tendsto_atTop.mul_const
        (Real.log (tolerance m))
    filter_upwards [(tendsto_order.mp (EReal.tendsto_coe.mpr ht)).1 y hy] with r hr
    refine hr.le.trans ?_
    rw [EReal.coe_mul, ← ENNReal.log_ofReal_of_pos (tolerance_pos m)]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmass ⟨r, r.property.le⟩).2)
      (EReal.coe_nonneg.mpr (by positivity))

private theorem moving_initialDataClass (lam : ℝ) (m : ℕ → ℕ)
    (U : NonpositiveTime → State) (hU : ∀ r k, U r ∈ spatialTests lam k (m k)) :
    (fun r => positiveProfile (U r).1) ∈ initialDataClass lam := by
  let f : InitialDatum := fun r => positiveProfile (U r).1
  have hc (R ν : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : NegativeReal, ∀ x : ℝ, |x| ≤ R →
      Real.log (f ⟨r, r.property.le⟩ x : ℝ) - ν * x ≤ M := by
    -- The common compact bound controls any fixed linear correction on the core.
    obtain ⟨k, hk⟩ := exists_nat_ge R
    refine ⟨(m k : ℝ) + |ν| * |R|, by positivity, fun r x hx => ?_⟩
    have hl := (hU ⟨r, r.property.le⟩ k).1 x (by linarith only [hx, hk])
    have hv := mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (abs_nonneg ν)
    have hn := neg_le_abs (ν * x)
    rw [abs_mul] at hn
    change logState (U ⟨r, r.property.le⟩) x - ν * x ≤ _
    linarith only [hl, hv, hn]
  -- Every slice is continuous and hence locally integrable by the static estimate.
  refine ⟨fun r => measurable_positiveProfile (U r), Eventually.of_forall (fun r =>
    static_locallyIntegrable _ (measurable_positiveProfile (U ⟨r, r.property.le⟩))
      (compact_logState_upper (U ⟨r, r.property.le⟩))), ?_, ?_⟩
  · intro hn
    have hL : 0 < |lam| := abs_pos.mpr hn
    let s := orientation lam
    have hs (x : ℝ) : |s * x| = |x| := by rw [abs_mul, orientation_abs, one_mul]
    have hss (x : ℝ) : s * (s * x) = x := by
      rw [← mul_assoc, orientation_mul_orientation, one_mul]
    have hsign (x : ℝ) : lam * x = |lam| * (s * x) := by
      calc
        lam * x = (s * |lam|) * x := congrArg (· * x) (slope_eq_orientation_mul lam)
        _ = _ := by ring
    have hright (r : NegativeReal) (k : ℕ) (x : ℝ) (hx : (m k : ℝ) < s * x) :
        |Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x| ≤ tolerance k * (s * x) := by
      have h := (hU ⟨r, r.property.le⟩ k).2
      simp only [hn, ↓reduceIte] at h
      have ht := h.1 (s * x) hx
      rw [show orientation lam * (s * x) = x from hss x] at ht
      change |logState (U ⟨r, r.property.le⟩) x - lam * x| ≤ _
      rwa [hsign x]
    -- W1 uses a fixed cone, and W2 uses the uniform upper bound on the full growing ray.
    refine ⟨⟨|lam| / 2, by positivity, by linarith,
      moving_cone_lower f lam (|lam| / 2) (by positivity) (by linarith)
        (fun k => ⟨m k, fun r x hx => hright r k x hx⟩), ?_⟩, ?_⟩
    · intro δ _ _
      unfold w2
      have hu := moving_normalized_upper f lam (fun _ x => 0 ≤ lam * x) (by
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        change tolerance k < ε at hk
        obtain ⟨M, hM, hMc⟩ := hc (m k) lam
        refine ⟨M, hM, fun r x hx => ?_⟩
        have hx' := (mul_nonneg_iff_of_pos_left hL).mp (hsign x ▸ hx)
        by_cases ht : (m k : ℝ) < s * x
        · have hb := (abs_le.mp (hright r k x ht)).2
          rw [← hs x, abs_of_nonneg hx']
          linarith only [hb, hM, mul_le_mul_of_nonneg_right hk.le hx']
        · have hc' : |x| ≤ (m k : ℝ) := by
            rw [← hs x, abs_of_nonneg hx']
            exact le_of_not_gt ht
          exact (hMc r x hc').trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x))))
      refine le_trans (limsup_le_limsup (hu := by isBoundedDefault)
        (hv := by isBoundedDefault) (Eventually.of_forall fun _ =>
          iSup_le fun x => iSup_le fun hx => iSup_le fun _ =>
            le_iSup_of_le x (le_iSup_of_le hx le_rfl))) hu
    · -- W3 keeps the one strict opposite-tail margin from the test at k = 0.
      let b := |lam| - tolerance (m 0)
      let ν := -(s * b)
      have hb : b < |lam| := sub_lt_self _ (tolerance_pos _)
      have heq : ν / lam = -b / |lam| := by
        apply (div_eq_div_iff hn (ne_of_gt hL)).mpr
        calc
          ν * |lam| = -b * (s * |lam|) := by dsimp [ν]; ring
          _ = -b * lam := congrArg (-b * ·) (slope_eq_orientation_mul lam).symm
      have hratio : -1 < ν / lam := by
        rw [heq]
        apply (lt_div_iff₀ hL).mpr
        linarith only [hb]
      refine ⟨ν, hratio, ?_⟩
      unfold w3
      apply moving_normalized_upper f ν (fun _ x => lam * x ≤ 0)
      intro ε hε
      obtain ⟨M, hM, hMc⟩ := hc (m 0) ν
      refine ⟨M, hM, fun r x hx => ?_⟩
      have hx' := nonpos_of_mul_nonpos_right (hsign x ▸ hx) hL
      by_cases ht : s * x < -(m 0 : ℝ)
      · have h := (hU ⟨r, r.property.le⟩ 0).2
        simp only [hn, ↓reduceIte] at h
        have htail := h.2 (s * x) ht
        rw [show orientation lam * (s * x) = x from hss x] at htail
        have heq : b * (-(s * x)) = ν * x := by dsimp [ν]; ring
        change logState (U ⟨r, r.property.le⟩) x ≤ b * (-(s * x)) at htail
        rw [heq] at htail
        exact (sub_nonpos.mpr htail).trans (add_nonneg hM (mul_nonneg hε.le (abs_nonneg x)))
      · have hc' : |x| ≤ (m 0 : ℝ) := by
          rw [← hs x, abs_of_nonpos hx']
          linarith only [le_of_not_gt ht]
        exact (hMc r x hc').trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x)))
  · intro hz
    -- At zero use the two-sided tail test and the same core bound at every time.
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun δ _ _ => ⟨?_, ?_⟩⟩
    · unfold w_zero_tail
      simpa only [zero_mul, sub_zero] using
        moving_normalized_upper f 0 (fun r x => δ * |(r : ℝ)| ≤ |x|) (by
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          change tolerance k < ε at hk
          obtain ⟨M, hM, hMc⟩ := hc (m k) 0
          refine ⟨M, hM, fun r x _ => ?_⟩
          by_cases ht : (m k : ℝ) < |x|
          · have h := (hU ⟨r, r.property.le⟩ k).2
            simp only [hz, ↓reduceIte] at h
            have hb := h.1 x ht
            change logState (U ⟨r, r.property.le⟩) x - 0 * x ≤ _
            simp only [zero_mul, sub_zero]
            linarith only [hb, hM, mul_le_mul_of_nonneg_right hk.le (abs_nonneg x)]
          · exact (hMc r x (le_of_not_gt ht)).trans
              (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x))))
    · apply moving_zero_core U (m 0)
      intro r
      simpa only [hz] using hU r 0

/-- `cor:1f1s` (KM-E8/KE20), with the retained-set repair in `def:HHla`:
the set K has one-time discarded probability at most η and contains a fixed
state u₀. Every sampled family taking all its values in K is admissible. The
proof uses u₀ to fill unsampled times. -/
theorem moving_competitor_control
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual) (lam : ℝ)
      (g : HermiteSobolev.HDual → State), Measurable g →
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) →
      let Tℕ := Set.range (fun n : ℕ => (n : ℝ≥0))
      ∀ η : ℝ≥0∞, 0 < η →
        ∃ K : Set State, MeasurableSet K ∧ M.probability (g ⁻¹' K)ᶜ ≤ η ∧
          ∃ u₀ : State, u₀ ∈ K ∧
            ∀ V : Tℕ → State, (∀ t, V t ∈ K) →
              (fun t => positiveProfile (V t).1) ∈ sampledInitialDataClass lam Tℕ := by
  intro M lam g hg hs Tℕ η hη
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let := M.isProbability
  -- Take the intersection of the retained tests and keep at least one state.
  let η' := min η (1 / 2 : ℝ≥0∞)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨m, hm⟩ := retain_spatialTests M.probability g hg lam hs η' hη'
  let K := ⋂ k, spatialTests lam k (m k)
  have hK : MeasurableSet K := MeasurableSet.iInter fun k => measurable_spatialTests lam k (m k)
  have hne : K.Nonempty := by
    by_contra he
    have h := hm.trans_lt hη'1
    rw [show (⋂ k, spatialTests lam k (m k)) = ∅ from not_nonempty_iff_eq_empty.mp he,
      preimage_empty, compl_empty, measure_univ] at h
    exact lt_irrefl _ h
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨K, hK, hm.trans (min_le_left _ _), u₀, hu₀, fun V hV => ?_⟩
  -- Fill unsampled times with the retained state and apply the uniform W bounds.
  classical
  let tOf (r : NonpositiveTime) : ℝ≥0 := ⟨-(r : ℝ), neg_nonneg.mpr r.property⟩
  let U (r : NonpositiveTime) : State :=
    if h : tOf r ∈ Tℕ then V ⟨tOf r, h⟩ else u₀
  have hU (r : NonpositiveTime) : U r ∈ K := by
    unfold U
    split
    · exact hV _
    · exact hu₀
  refine ⟨fun r => positiveProfile (U r).1,
    moving_initialDataClass lam m U (fun r k => mem_iInter.mp (hU r) k), ?_⟩
  funext t
  have ht : tOf ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩ = t.1 :=
    Subtype.ext (neg_neg _)
  simp only [sampledInitialDatum, U, ht, t.property, dite_true]

end

end KPZErgodicity

end
