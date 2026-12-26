module

public import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.Synchronization.StateHasSlopeGrowth
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
import KPZErgodicity.Main.Provider.Busemann.BusemannEternalDomainAe

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set AppendixC
open scoped Topology ENNReal

-- Real tolerances suffice for the extended-real upper and lower limits in def:initF.
private theorem limsup_nonpos_of_eventually_le {α : Type*} {L : Filter α} {f : α → EReal}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, f z ≤ (ε : EReal)) : limsup f L ≤ 0 := by
  apply EReal.le_of_forall_lt_iff_le.mp
  intro ε hε
  exact limsup_le_of_le (by isBoundedDefault) (h ε (EReal.coe_pos.mp hε))

private theorem liminf_nonneg_of_eventually_ge {α : Type*} {L : Filter α} {f : α → EReal}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in L, ((-ε : ℝ) : EReal) ≤ f z) : 0 ≤ liminf f L := by
  by_contra hn
  obtain ⟨a, ha, ha0⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hn)
  have hneg : a < 0 := by exact_mod_cast ha0
  have he := h (-a) (neg_pos.mpr hneg)
  rw [neg_neg] at he
  exact ha.not_ge (le_liminf_of_le (by isBoundedDefault) he)

-- Extract a pointwise error bound on each compact window in bus:exp1.
private theorem remote_window_bound (b : ContinuousCocycle) (lam C : ℝ)
    (hw : Tendsto (cocycleRemoteWindowError b lam C) negativeInfinity (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ, |x| ≤ C * |r.1| →
      |b ((r.1, 0), (r.1, x)) - lam * x| ≤ ε * |r.1| := by
  have he := ENNReal.tendsto_nhds_zero.mp hw (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [he] with r hr x hx
  have hinv : 0 ≤ |r.1|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  let y : Icc (-C * |r.1|) (C * |r.1|) := ⟨x, by
    rw [neg_mul]
    exact abs_le.mp hx⟩
  have hp : ENNReal.ofReal (|r.1|⁻¹ * |b ((r.1, 0), (r.1, x)) - lam * x|) ≤
      cocycleRemoteWindowError b lam C r := by
    rw [ENNReal.ofReal_mul hinv]
    exact mul_le_mul_right (le_iSup (fun q : Icc (-C * |r.1|) (C * |r.1|) =>
      ENNReal.ofReal |cocycleSpatialError b lam r.1 q.1|) y) _
  have hscaled := (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hp.trans hr)
  have hdiv : |b ((r.1, 0), (r.1, x)) - lam * x| / |r.1| ≤ ε := by
    simpa only [div_eq_mul_inv, mul_comm] using hscaled
  exact (div_le_iff₀ (abs_pos.mpr (ne_of_lt r.2))).mp hdiv

-- Extract the uniform normalized upper error of bus:exp2.
private theorem remote_global_bound (b : ContinuousCocycle) (lam : ℝ)
    (hg : Tendsto (cocycleRemoteGlobalError b lam) negativeInfinity (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ x : ℝ,
      (b ((r.1, 0), (r.1, x)) - lam * x) / (|r.1| + |x|) ≤ ε := by
  have he := ENNReal.tendsto_nhds_zero.mp hg (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [he] with r hr x
  have hp : ENNReal.ofReal (|cocycleSpatialError b lam r.1 x| / (|r.1| + |x|)) ≤
      cocycleRemoteGlobalError b lam r :=
    le_iSup (fun y => ENNReal.ofReal (|cocycleSpatialError b lam r.1 y| / (|r.1| + |y|))) x
  exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
    ((ENNReal.ofReal_le_ofReal_iff hε.le).mp (hp.trans hr))

-- The cone in W1 lies inside the window of width |lam| + δ.
private theorem signed_window_w1 (b : ContinuousCocycle) (lam δ : ℝ)
    (hw : Tendsto (cocycleRemoteWindowError b lam (|lam| + δ)) negativeInfinity (𝓝 0))
    (f : InitialDatum)
    (hf : ∀ r x, Real.log (f r x : ℝ) = b ((r.1, 0), (r.1, x))) :
    w1 f lam δ := by
  unfold w1
  apply liminf_nonneg_of_eventually_ge
  intro ε hε
  filter_upwards [remote_window_bound b lam _ hw ε hε] with r hr
  have hrpos : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2)
  have hlow : ((-ε * |r.1| : ℝ) : EReal) ≤
      ⨅ (x : ℝ) (_ : |x / r.1 + lam| ≤ δ),
        ((Real.log (f ⟨r.1, r.2.le⟩ x : ℝ) - lam * x : ℝ) : EReal) := by
    refine le_iInf fun x => le_iInf fun hx => EReal.coe_le_coe ?_
    have hcone : |x / r.1| ≤ |lam| + δ := by
      have h := abs_add_le (x / r.1 + lam) (-lam)
      rw [← sub_eq_add_neg, add_sub_cancel_right, abs_neg] at h
      exact h.trans (by linarith only [hx])
    have hwindow : |x| ≤ (|lam| + δ) * |r.1| :=
      (div_le_iff₀ hrpos).mp (by simpa only [abs_div] using hcone)
    rw [hf]
    simpa only [neg_mul] using (neg_le_neg (hr x hwindow)).trans (neg_abs_le _)
  have hscaled := mul_le_mul_of_nonneg_left hlow
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hrpos.le))
  have hcancel : |r.1|⁻¹ * (-ε * |r.1|) = -ε := by field_simp
  simpa only [← EReal.coe_mul, hcancel] using hscaled

-- On [-1,1], bus:exp1 at slope zero bounds the density from below.
private theorem signed_window_zero_core (b : ContinuousCocycle)
    (hw : Tendsto (cocycleRemoteWindowError b 0 1) negativeInfinity (𝓝 0))
    (f : InitialDatum)
    (hf : ∀ r x, (f r x : ℝ) = Real.exp (b ((r.1, 0), (r.1, x))))
    (hc : ∀ r, Continuous (fun x => (f r x : ℝ))) :
    w_zero_core f 1 := by
  refine ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · have hi : IntegrableOn (fun x => (f ⟨r.1, r.2.le⟩ x : ℝ)) (Icc (-1) 1) volume :=
      (hc _).locallyIntegrable.integrableOn_isCompact isCompact_Icc
    exact ⟨hi, by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        fun x => (f ⟨r.1, r.2.le⟩ x).2.le)]
      exact ENNReal.ofReal_lt_top⟩
  · apply liminf_nonneg_of_eventually_ge
    intro ε hε
    have htime : ∀ᶠ r : NegativeReal in negativeInfinity, r.1 ≤ -1 :=
      tendsto_comap.eventually (eventually_le_atBot (-1 : ℝ))
    filter_upwards [htime, remote_window_bound b 0 1 hw ε hε] with r hr hb
    have hrpos : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2)
    have hrone : 1 ≤ |r.1| := by rw [abs_of_neg r.2]; linarith
    -- Integrate the constant lower envelope over the core of length two.
    have hmass : ENNReal.ofReal (Real.exp (-ε * |r.1|)) ≤
        ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (f ⟨r.1, r.2.le⟩ x : ℝ) := by
      calc
        _ ≤ ∫⁻ _ in Icc (-1 : ℝ) 1, ENNReal.ofReal (Real.exp (-ε * |r.1|)) := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact le_mul_of_one_le_right' (by norm_num)
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          have hwindow : |x| ≤ 1 * |r.1| := by
            rw [one_mul]
            exact (abs_le.mpr hx).trans hrone
          have herr := hb x hwindow
          rw [zero_mul, sub_zero] at herr
          rw [hf]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (by simpa only [neg_mul] using (neg_le_neg herr).trans (neg_abs_le _)))
    -- Monotonicity of the extended logarithm preserves the lower estimate.
    have hlog := ENNReal.log_monotone hmass
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hscaled := mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hrpos.le))
    have hcancel : |r.1|⁻¹ * (-ε * |r.1|) = -ε := by field_simp
    simpa only [← EReal.coe_mul, hcancel] using hscaled

-- Convert both remote limits to the conditions of def:initF on the exponential slices.
private theorem signed_slices_mem_initialDataClass (b : ContinuousCocycle) (lam : ℝ)
    (hw : ∀ C : ℝ, 0 < C →
      Tendsto (cocycleRemoteWindowError b lam C) negativeInfinity (𝓝 0))
    (hg : Tendsto (cocycleRemoteGlobalError b lam) negativeInfinity (𝓝 0))
    (f : InitialDatum)
    (hf : ∀ r x, (f r x : ℝ) = Real.exp (b ((r.1, 0), (r.1, x)))) :
    f ∈ initialDataClass lam := by
  have hc (r : NonpositiveTime) : Continuous (fun x => (f r x : ℝ)) := by
    simp_rw [hf]
    exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hlog (r : NonpositiveTime) (x : ℝ) :
      Real.log (f r x : ℝ) = b ((r.1, 0), (r.1, x)) := by rw [hf, Real.log_exp]
  refine ⟨fun r => (hc r).measurable.subtype_mk, Eventually.of_forall
    (fun r => (hc ⟨r.1, r.2.le⟩).locallyIntegrable), ?_, ?_⟩
  · intro hlam
    let δ₀ := |lam| / 2
    have hδ : 0 < δ₀ := half_pos (abs_pos.mpr hlam)
    refine ⟨⟨δ₀, hδ, half_lt_self (abs_pos.mpr hlam),
      signed_window_w1 b lam δ₀ (hw _ (add_pos_of_nonneg_of_pos (abs_nonneg _) hδ))
        f hlog, ?_⟩, 0, by simp, ?_⟩
    · -- The global error controls every same-sign exterior.
      intro δ _ _
      unfold w2
      apply limsup_nonpos_of_eventually_le
      intro ε hε
      filter_upwards [remote_global_bound b lam hg ε hε] with r hr
      refine iSup_le fun x => iSup_le fun _ => iSup_le fun _ => EReal.coe_le_coe ?_
      rw [hlog]
      exact hr x
    · -- On the opposite half-line the tilt is nonpositive, so use witness zero.
      unfold w3
      apply limsup_nonpos_of_eventually_le
      intro ε hε
      filter_upwards [remote_global_bound b lam hg ε hε] with r hr
      refine iSup_le fun x => iSup_le fun hx => EReal.coe_le_coe ?_
      rw [hlog, zero_mul, sub_zero]
      exact (div_le_div_of_nonneg_right (by linarith only [hx]) (by positivity)).trans (hr x)
  · -- At zero slope the same global estimate controls every exterior of the core.
    intro hlam
    subst lam
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun δ _ _ => ⟨?_,
      signed_window_zero_core b (hw 1 zero_lt_one) f hf hc⟩⟩
    unfold w_zero_tail
    apply limsup_nonpos_of_eventually_le
    intro ε hε
    filter_upwards [remote_global_bound b 0 hg ε hε] with r hr
    refine iSup_le fun x => iSup_le fun _ => EReal.coe_le_coe ?_
    rw [hlog]
    simpa only [zero_mul, sub_zero] using hr x

-- Write the fixed-time absolute error as a bound on the normalized logarithm.
private theorem fixed_log_error (b : ContinuousCocycle) (lam : ℝ)
    (hg : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : {x : ℝ // x ≠ 0} in comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop,
      abs ((b ((0, 0), (0, x.1)) - lam * x.1) / |x.1|) ≤ ε := by
  have h := ENNReal.tendsto_nhds_zero.mp hg (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [h] with x hx
  have hr := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hx
  rw [abs_div, abs_abs, div_eq_mul_inv, mul_comm]
  exact hr

-- The anchored growth estimate supplies the Gaussian integrability of the profile.
private theorem signed_profile_gaussian (b : ContinuousCocycle) (lam : ℝ)
    (hg : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    ∀ a : ℝ, 0 < a → Integrable (fun x =>
      Real.exp (-(a * x ^ 2)) * Real.exp (b ((0, 0), (0, x)))) volume := by
  exact (she_initial_data_of_anchored_spatial_growth b 0 lam hg).2.2

-- A change of representative adds a constant to the logarithm. Its normalized
-- contribution vanishes at spatial infinity, leaving both slopes unchanged.
private theorem signed_profile_slope (b : ContinuousCocycle) (lam : ℝ)
    (hg : Tendsto (busemannAnchoredSpatialGrowthError b lam 0)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (f : ℝ → PositiveReal) (a : ℝ)
    (hf : ∀ x, Real.log (f x : ℝ) = b ((0, 0), (0, x)) + a) :
    has_slope_growth f lam := by
  let L := comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop
  have herr : Tendsto (fun x : {x : ℝ // x ≠ 0} =>
      (b ((0, 0), (0, x.1)) - lam * x.1) / |x.1|) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [fixed_log_error b lam hg (ε / 2) (half_pos hε)] with x hx
    rw [Real.dist_eq, sub_zero]
    exact hx.trans_lt (half_lt_self hε)
  have hconst : Tendsto (fun x : {x : ℝ // x ≠ 0} => a / |x.1|) L (𝓝 0) := by
    have hinv : Tendsto (fun x : {x : ℝ // x ≠ 0} => |x.1|⁻¹) L (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_comap
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul a
  have hlog : Tendsto (fun x : {x : ℝ // x ≠ 0} =>
      (Real.log (f x.1 : ℝ) - lam * x.1) / |x.1|) L (𝓝 0) := by
    refine Tendsto.congr ?_ (by simpa only [zero_add] using herr.add hconst)
    intro x
    rw [hf, ← add_div]
    congr 1
    ring
  -- Restrict the common spatial limit to each ray.
  have hp : Tendsto (fun x : PositiveReal => (⟨x.1, x.2.ne'⟩ : {x : ℝ // x ≠ 0}))
      positiveInfinity L := by
    apply tendsto_comap_iff.mpr
    exact tendsto_comap.congr (fun x => (abs_of_pos x.2).symm)
  have hn : Tendsto (fun x : NegativeReal => (⟨x.1, x.2.ne⟩ : {x : ℝ // x ≠ 0}))
      negativeInfinity L := tendsto_comap_iff.mpr (tendsto_abs_atBot_atTop.comp tendsto_comap)
  have hright : Tendsto (fun x : PositiveReal => Real.log (f x.1 : ℝ) / x.1)
      positiveInfinity (𝓝 lam) := by
    refine Tendsto.congr ?_ (by simpa only [zero_add] using (hlog.comp hp).add_const lam)
    intro x
    change (Real.log (f x.1 : ℝ) - lam * x.1) / |x.1| + lam = _
    rw [abs_of_pos x.2, sub_div, mul_div_cancel_right₀ _ x.2.ne', sub_add_cancel]
  have hleft : Tendsto (fun x : NegativeReal => Real.log (f x.1 : ℝ) / |x.1|)
      negativeInfinity (𝓝 (-lam)) := by
    refine Tendsto.congr ?_ (by simpa only [zero_add] using (hlog.comp hn).add_const (-lam))
    intro x
    change (Real.log (f x.1 : ℝ) - lam * x.1) / |x.1| + -lam = _
    rw [abs_of_neg x.2, div_neg, sub_div, mul_div_cancel_right₀ _ x.2.ne]
    ring
  -- Compare the two ray limits for G1 and G2, and retain the two-sided bound for G3.
  refine ⟨fun hl => ⟨?_, hright⟩, fun hl => ⟨?_, ?_⟩, fun hl => ?_⟩
  · have he := (EReal.tendsto_coe.mpr hleft).eventually
      (eventually_le_nhds (show ((-lam : ℝ) : EReal) < 0 by exact_mod_cast neg_neg_of_pos hl))
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt (EReal.coe_pos.mpr hl)
  · simpa only [abs_of_neg hl] using hleft
  · have he := (EReal.tendsto_coe.mpr hright).eventually (eventually_le_nhds (show (lam : EReal) < 0 by exact_mod_cast hl))
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt
      (EReal.coe_pos.mpr (abs_pos.mpr hl.ne))
  · subst lam
    unfold g3
    apply limsup_nonpos_of_eventually_le
    intro ε hε
    have he := (EReal.tendsto_coe.mpr hlog).eventually
      (eventually_le_nhds (EReal.coe_pos.mpr hε))
    simpa only [zero_mul, sub_zero] using he

/-- The remote estimates `bus:exp1`–`bus:exp2` give the exponential datum in
`def:fla` membership in `def:initF` for every slope and sign on one event.
This datum is used downstream for basin membership in `thm:1f1s.finH`.
The time-zero profile of `f-la6` has the positivity and normalization of
`thm:1f1s.f>0`, and `bus:exp3` gives its fixed-time `G1`–`G3` qualifications
in `cor:1f1s`. -/
theorem signed_growth_initial_data
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B),
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign),
      ∃ F : AppendixC.InitialDatum,
        F ∈ AppendixC.initialDataClass lam ∧
        (∀ r x, (F r x : ℝ) =
          Real.exp (B ω lam sig (((r : ℝ), 0), ((r : ℝ), x)))) ∧
        (∀ x, 0 < attractorProfile (B ω) lam sig x) ∧
        Continuous (attractorProfile (B ω) lam sig) ∧
        attractorProfile (B ω) lam sig 0 = 1 ∧
        ∃ u : AppendixCExtension.State, is_attractor_state (B ω) lam sig u ∧
          state_has_slope_growth u lam := by
  intro M hP hrecall B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  -- C1 supplies the raw laws and identifies the canonical signed field with B.
  obtain ⟨W, Z, B₀, hW, hrecall₀, hZ, hB₀, _, heq₀⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall₀ Z hZ B₀ hB₀
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  -- Descend the simultaneous remote bounds and the equality on the same fiber.
  have hg := extended_cocycle_growth_provider ι P W hW hrecall₀ Z hZ BM hBM _ hdense ν hces F hF
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hg.and heq)
  have hfixed := busemann_anchored_spatial_growth_provider ι P W hW hrecall₀ Z hZ B₀ hB₀
  obtain ⟨E, hEm, hEone, hE⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall₀ Z hZ B₀ hB₀).2.2.2
  let : IsProbabilityMeasure P.1 := P.2.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).mpr hEone
  rw [hP] at heq₀ ⊢
  filter_upwards [hdesc, hfixed, hEae, heq₀] with ω hω hsp hωE hmodel
  obtain ⟨c, hremote, hfield⟩ := hω
  change F (ω, c) = B₀ ω at hfield
  rw [hfield] at hremote
  rw [← hmodel.2]
  intro lam sig
  let b := B₀ ω lam sig
  let f : InitialDatum := fun r x =>
    ⟨Real.exp (b ((r.1, 0), (r.1, x))), Real.exp_pos _⟩
  have hf : ∀ r x, (f r x : ℝ) = Real.exp (b ((r.1, 0), (r.1, x))) := fun _ _ => rfl
  have hadm := signed_slices_mem_initialDataClass b lam (hremote lam sig).1 (hremote lam sig).2.1 f hf
  -- Cocycle additivity at the repeated origin gives the value one after exponentiation.
  have hzero : b ((0, 0), (0, 0)) = 0 := by
    have h := (hE ω hωE).2.2.1 lam sig 0 0 0 0 0 0
    exact add_left_cancel (h.trans (add_zero _).symm)
  let g := attractorProfile (B₀ ω) lam sig
  have hgexp (x : ℝ) : g x = Real.exp (b ((0, 0), (0, x))) := rfl
  have hpos (x : ℝ) : 0 < g x := hgexp x ▸ Real.exp_pos _
  have hone : g 0 = 1 := by rw [hgexp, hzero, Real.exp_zero]
  -- Fixed-time growth gives Gaussian integrability and hence the normalized state.
  have hgauss := signed_profile_gaussian b lam (hsp 0 lam sig)
  let u : AppendixCExtension.State := ⟨⟨g, g.continuous, hpos, fun a ha => by
    simp_rw [hgexp]
    rw [← ofReal_integral_eq_lintegral_ofReal (hgauss a ha) (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top⟩, hone⟩
  refine ⟨f, hadm, hf, hpos, g.continuous, hone, u, fun _ => rfl, ?_⟩
  -- Normalization identifies every representative up to its positive value at zero.
  intro v hv
  apply signed_profile_slope b lam (hsp 0 lam sig) (positiveProfile v) (Real.log (v.1 0))
  intro x
  have hx : v.1 x / v.1 0 = g x :=
    congrArg (fun w : AppendixCExtension.State => w.1.1 x) hv
  have hvx := (div_eq_iff (v.2.2.1 0).ne').mp hx
  change Real.log (v.1 x) = _
  rw [hvx, Real.log_mul (hpos x).ne' (v.2.2.1 0).ne', hgexp, Real.log_exp]

end KPZErgodicity

end
