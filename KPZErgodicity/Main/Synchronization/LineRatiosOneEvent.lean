module

public import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
public import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimits
public import KPZErgodicity.Main.Provider.LineSpatialBounds.LineSourceSpatialBounds

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

private theorem line_spatial_multiplier_exp_le (eps : Set.Ioi (0 : ℝ))
    (lam x A c b : ℝ) (hb : b ≤ A + c * |x|) :
    lineSpatialBoundMultiplier eps lam x * Real.exp b ≤
      ((1 + eps.1) ^ 2 * Real.exp A) * Real.exp ((2 * (|lam| + 5) + c) * |x|) := by
  let d := 2 * (|lam| + 5) * |x|
  have hd : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr (by dsimp [d]; positivity)
  have heps : 0 ≤ 1 + eps.1 := add_nonneg zero_le_one eps.2.le
  -- Bound the constant term of the printed multiplier by the same exponential.
  have hm : 1 + eps.1 * Real.exp d ≤ (1 + eps.1) * Real.exp d := by
    rw [add_mul, one_mul]
    exact add_le_add_left hd _
  calc
    lineSpatialBoundMultiplier eps lam x * Real.exp b
        ≤ ((1 + eps.1) * ((1 + eps.1) * Real.exp d)) * Real.exp (A + c * |x|) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm heps)
            (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le
            (mul_nonneg heps (mul_nonneg heps (Real.exp_pos _).le))
    _ = ((1 + eps.1) ^ 2 * Real.exp A) * Real.exp ((2 * (|lam| + 5) + c) * |x|) := by
      have hrate : (2 * (|lam| + 5) + c) * |x| = d + c * |x| := by
        dsimp [d]
        ring
      rw [hrate, Real.exp_add A, Real.exp_add d]
      ring

private theorem model_reference_line_spatial_majorant
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
          ∀ x : ℝ, ∃ v : ℝ,
            is_line_source_ratio (Z ω) F r 0 0 0 x v ∧
            v ≤ K * Real.exp (c * |x|) := by
  classical
  -- Construct the reference extension as in cor:what->w, retaining agreement at dense slopes.
  let D := rationalBusemannSlopes
  let : Countable D := (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense D := Rat.denseRange_cast
  obtain ⟨V₀, hV₀, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let V : HermiteSobolev.L2Actions := ⟨V₀, hV₀⟩
  obtain ⟨T₀, hT₀, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι V
  let T : HermiteSobolev.TestActions ι V := ⟨T₀, hT₀⟩
  obtain ⟨BM, ⟨hBMprob, hBM⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hBMprob
  obtain ⟨U, hr, hk, hU, ν, S, hν, hS, hprob, hweak, hbase, hcompleted,
    htrans, hindep, hpair, hspatial, herg⟩ :=
    exists_extended_probability_law_provider ι V T P W hW hrecall Z hZ BM hBM D hdense
  let : IsProbabilityMeasure ν := hν
  obtain ⟨G, _, hequal, _, ⟨A, hAm, hAone, hA⟩, hagree⟩ :=
    exists_signed_busemann_extension_provider ι V T P W hW hrecall Z hZ BM hBM D hdense ν
      ⟨U, hr, hk, hU, S, hν, hS, hprob, hweak, hbase, hcompleted,
        htrans, hindep, hpair, hspatial, herg⟩
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  have hAae : ∀ᵐ p ∂extendedProbability ν, p ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hAone
  have hG : is_dense_signed_extension ν G := by
    filter_upwards [hAae] with p hp
    intro lam sig ⟨⟨s, x⟩, ⟨t, y⟩⟩
    exact (hA p hp).1 lam sig s x t y
  have hces : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hν, hS, hweak⟩
  -- Identify the signed extension with the original field by the common point ratios.
  have hpoint := extended_point_ratio_limit_provider ι P W hW hrecall Z hZ BM hBM D hdense ν
    hces G hG
  have hEq := extended_busemann_eq_original_ae P.1 W Z B hB ν hcompleted G hG hagree
    (fun q => hequal q) hpoint
  have hAgree : ∀ᵐ p ∂extendedProbability ν, ∀ a : D,
      G p a.1 .minus = extendedBusemann p a :=
    ae_all_iff.mpr fun a => (hagree a).mono fun _ h => h.1
  -- Descend the spatial estimates and shape together with both field identifications.
  obtain ⟨E, hEm, hEone, hbounds⟩ :=
    line_source_spatial_bounds_provider ι P W hW hrecall Z hZ BM hBM D hdense ν hces
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hShape := (cesaro_flank_shape_events ι P W hW hrecall Z hZ BM hBM D ν hces).2
  have hFiber := exists_fiber_witness_ae ν P.1 hbase _
    (hEae.and (hAgree.and (hShape.and hEq)))
  filter_upwards [hFiber] with ω hω
  obtain ⟨fiber, hp, hDenseEq, hShape, hEq⟩ := hω
  change G (ω, fiber) = B ω at hEq
  -- At time zero the dense shape gives a linear bound for each comparison cocycle.
  have hGrowth (a : D) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ,
      B ω a.1 .minus ((0, 0), (0, x)) ≤ A + (|a.1| + 1) * |x| := by
    obtain ⟨A, hA, herr⟩ := line_spatial_anchored_error_bound
      (extendedBusemann (ω, fiber) a) a 0 le_rfl (hShape a)
    refine ⟨A, hA, fun x => ?_⟩
    have hSpatial := (abs_le.mp (herr 0 x (by simp))).2
    have hTilt : a.1 * x ≤ |a.1| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
    rw [← hEq, hDenseEq a]
    linarith only [hSpatial, hTilt]
  -- Take flanks strictly on either side and leave a positive gap to both.
  intro lam F hF
  obtain ⟨l, hlD, hl⟩ := hdense.exists_lt lam
  obtain ⟨u, huD, hu⟩ := hdense.exists_gt lam
  let lower : D := ⟨l, hlD⟩
  let upper : D := ⟨u, huD⟩
  let eps : Set.Ioi (0 : ℝ) := ⟨min (lam - l) (u - lam), lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)⟩
  have hGap : lam ∈ Set.Icc (lower.1 + eps.1) (upper.1 - eps.1) := by
    exact ⟨(add_le_add_right (min_le_left (lam - l) (u - lam)) l).trans_eq (by ring),
      (le_sub_comm.mp (min_le_right (lam - l) (u - lam)))⟩
  obtain ⟨R, hR, hAt⟩ := hbounds (ω, fiber) hp lower upper (hl.trans hu) eps lam hGap F hF 1
    zero_lt_one
  have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hRneg : R < 0 := hR.trans (by norm_num)
  obtain ⟨Al, hAl, hLower⟩ := hGrowth lower
  obtain ⟨Au, _, hUpper⟩ := hGrowth upper
  let A := max Al Au
  let c := max |l| |u| + 1
  let K := (1 + eps.1) ^ 2 * Real.exp A
  have hK : 1 ≤ K := by
    have he : 1 ≤ 1 + eps.1 := le_add_of_nonneg_right eps.2.le
    rw [show K = (1 + eps.1) * (1 + eps.1) * Real.exp A by simp only [K, pow_two]]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he he)
      (Real.one_le_exp_iff.mpr (hAl.trans (le_max_left _ _)))
  refine ⟨K, 2 * (|lam| + 5) + c, R, zero_lt_one.trans_le hK, by dsimp [c]; positivity, hRneg, ?_⟩
  intro r hr x
  obtain ⟨hRight, hLeft⟩ := hAt 0 h0 0 h0 r hr
  -- The same prefactor and rate bound either dense cocycle after identifying it with B.
  have hEnvelope (a : D) (A' : ℝ) (hA' : A' ≤ A) (ha : |a.1| ≤ max |l| |u|)
      (hx : B ω a.1 .minus ((0, 0), (0, x)) ≤ A' + (|a.1| + 1) * |x|) :
      lineSpatialBoundMultiplier eps lam x *
        Real.exp (extendedBusemann (ω, fiber) a ((0, 0), (0, x))) ≤
          K * Real.exp ((2 * (|lam| + 5) + c) * |x|) := by
    rw [← hDenseEq a, hEq]
    apply line_spatial_multiplier_exp_le
    exact hx.trans (add_le_add hA' (mul_le_mul_of_nonneg_right (add_le_add_left ha 1) (abs_nonneg x)))
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨v, hv, hle⟩ := hLeft x hx
    exact ⟨v, hv, hle.trans (hEnvelope lower Al (le_max_left _ _) (le_max_left _ _) (hLower x))⟩
  · -- At the basepoint, the positive finite denominator also serves as numerator.
    obtain ⟨_, hv, _⟩ := hRight 1 zero_lt_one
    obtain ⟨hrs, _, _, hden, _⟩ := hv
    refine ⟨1, ⟨hrs, hrs, hden, hden, (div_self hden.2.ne').symm⟩, ?_⟩
    simpa only [abs_zero, mul_zero, Real.exp_zero, mul_one] using hK
  · obtain ⟨v, hv, hle⟩ := hRight x hx
    exact ⟨v, hv, hle.trans (hEnvelope upper Au (le_max_right _ _) (le_max_right _ _) (hUpper x))⟩

/-- On a common event the CDRP line ratios have the limit in `eq:buslim2` off
the exceptional slopes and the spatial majorant used in `thm:1f1s.att` at all
slopes, using the equal-time bounds in `l2p-bnds` (D2). -/
theorem model_line_ratios_one_event
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B),
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      (lam ∉ exceptionalSlopes (B ω) →
        ∃ heq : lam ∈ equalSignDomain (B ω),
          is_line_busemann_limit (M.green ω) (B ω) ⟨lam, heq⟩ F) ∧
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
          ∀ x : ℝ, ∃ v : ℝ,
            is_line_source_ratio (M.green ω) F r 0 0 0 x v ∧
            v ≤ K * Real.exp (c * |x|) := by
  intro M hP hrecall B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  -- C1 identifies the raw reference fields with the supplied completed model.
  obtain ⟨W₀, Z₀, B₀, hW₀, hr₀, hZ₀, hB₀, _, heq⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  obtain ⟨E, hEm, hEone, hLine⟩ := line_busemann_limits_provider ι P W₀ hW₀ hr₀ Z₀ hZ₀ B₀ hB₀
  have hSpatial := model_reference_line_spatial_majorant ι P W₀ hW₀ hr₀ Z₀ hZ₀ B₀ hB₀
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E := by
    let : IsProbabilityMeasure P.1 := P.property.1
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
      ⟨measure_univ (μ := P.1)⟩
    exact (mem_ae_iff_prob_eq_one hEm).2 hEone
  -- Transfer both conclusions on the common event before specializing the slope or datum.
  rw [hP] at heq ⊢
  filter_upwards [hEae, hSpatial, heq] with ω hω hSpatial ⟨hz, hb⟩
  have hLimit := (hLine ω hω).2
  rw [hz, hb] at hLimit
  rw [hz] at hSpatial
  intro lam F hF
  refine ⟨fun hlam => ?_, hSpatial lam F hF⟩
  obtain ⟨he, hf⟩ := hLimit lam hlam
  exact ⟨he, hf F hF⟩

end KPZErgodicity

end
