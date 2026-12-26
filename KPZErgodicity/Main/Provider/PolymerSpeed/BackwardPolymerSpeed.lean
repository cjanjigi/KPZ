module

public import KPZErgodicity.Frozen.Main.PolymerSpeed.IsPolymerRatioLimit
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerFiniteDimensionalLdp
public import KPZErgodicity.Frozen.Main.PolymerSpeed.HasBackwardPolymerSpeed
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
public import KPZErgodicity.Main.Provider.PolymerSpeed.BackwardPolymerRatioLimit
public import KPZErgodicity.Main.Provider.PolymerDeviations.BackwardPolymerFiniteDimensionalLdp
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace KPZErgodicity

open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

-- `eq:polyMG` is oriented from `(t,y)` to `(s,x)`, whereas `eq:buslim`
-- compares the reversed endpoints. Exchanging endpoints in `eq:buslim`
-- gives the ratio used here. Its exponential is the reciprocal recovery
-- exponential in the displayed `Bproc.d` recovery integrals; `Bproc.b`
-- identifies the corresponding cocycle increments.
private theorem ratio_limit_eq_busemann_of_subsequence
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (t y s x : ℝ) (X : BackwardPolymerPath t) (value : ℝ)
    (lam : equalSignDomain b)
    (hpoint : is_point_busemann_limit z b lam)
    (hratio : is_polymer_ratio_limit z t y s x X value)
    (r : ℕ → BackwardPolymerTime t)
    (hr : Tendsto r atTop (backwardPolymerTimeFilter t))
    (hvelocity : Tendsto (fun n => X ⟨(r n).1, (r n).2.1⟩ / (r n).1)
      atTop (𝓝 (-lam.1))) :
    value = Real.exp (unsignedBusemann b lam ((t, y), (s, x))) := by
  -- Put the two fixed endpoints in a single box for the point-ratio limit.
  let C : ℝ := |t| + |y| + |s| + |x| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbox : ((t, y), (s, x)) ∈ ratioEndpointBox C := by
    dsimp [ratioEndpointBox, C]
    have ht := abs_nonneg t
    have hy := abs_nonneg y
    have hs := abs_nonneg s
    have hx := abs_nonneg x
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨R, δ, hR, hδ, hpoint'⟩ := hpoint C (ε / 2) hC (by positivity)
  have htime : ∀ᶠ n in atTop, (r n).1 ≤ R :=
    hr.eventually ((show Tendsto (fun u : BackwardPolymerTime t => u.1)
      (backwardPolymerTimeFilter t) atBot from tendsto_comap).eventually
        (eventually_le_atBot R))
  have hvel : ∀ᶠ n in atTop, |X ⟨(r n).1, (r n).2.1⟩ / (r n).1 + lam.1| < δ := by
    have h := (Metric.tendsto_nhds.mp hvelocity) δ hδ
    filter_upwards [h] with n hn
    simpa only [Real.dist_eq, sub_neg_eq_add] using hn
  have hrat := hr.eventually (hratio (ε / 2) (by positivity))
  -- At one sufficiently early time, both limits use the same kernel ratio.
  obtain ⟨n, hn, hv, hw⟩ := (htime.and (hvel.and hrat)).exists
  obtain ⟨a, ha, haε⟩ := hpoint' (r n).1 hn _ hv _ hbox
  obtain ⟨c, hc, hcε⟩ := hw
  obtain ⟨_, _, _, haeq⟩ := ha
  obtain ⟨_, _, _, hceq⟩ := hc
  have hac : a = c := haeq.trans hceq.symm
  rw [hac] at haε
  rw [Real.dist_eq]
  have h1 := abs_sub_lt_iff.mp haε
  have h2 := abs_sub_lt_iff.mp hcε
  apply le_of_lt
  apply abs_sub_lt_iff.mpr
  constructor <;> linarith

-- Compare the two characteristic limits at rational endpoints, then take s ↑ t.
private theorem busemann_profiles_eq_of_two_subsequences
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (t y : ℝ) (X : BackwardPolymerPath t) (lam mu : equalSignDomain b)
    (hlam : is_point_busemann_limit z b lam)
    (hmu : is_point_busemann_limit z b mu)
    (hratio : ∀ s x : ℚ, (s : ℝ) < t → ∃ value : ℝ,
      is_polymer_ratio_limit z t y s x X value)
    (r q : ℕ → BackwardPolymerTime t)
    (hr : Tendsto r atTop (backwardPolymerTimeFilter t))
    (hq : Tendsto q atTop (backwardPolymerTimeFilter t))
    (hrvel : Tendsto (fun n => X ⟨(r n).1, (r n).2.1⟩ / (r n).1)
      atTop (𝓝 (-lam.1)))
    (hqvel : Tendsto (fun n => X ⟨(q n).1, (q n).2.1⟩ / (q n).1)
      atTop (𝓝 (-mu.1))) :
    ∀ x : ℝ, unsignedBusemann b lam ((t, y), (t, x)) =
      unsignedBusemann b mu ((t, y), (t, x)) := by
  have hrat (x : ℚ) : unsignedBusemann b lam ((t, y), (t, x)) =
      unsignedBusemann b mu ((t, y), (t, x)) := by
    let f (s : ℝ) := unsignedBusemann b lam ((t, y), (s, (x : ℝ)))
    let g (s : ℝ) := unsignedBusemann b mu ((t, y), (s, (x : ℝ)))
    have hf : Continuous f := (unsignedBusemann b lam).continuous.comp (by fun_prop)
    have hg : Continuous g := (unsignedBusemann b mu).continuous.comp (by fun_prop)
    have hclosed : IsClosed {s | f s = g s} := isClosed_eq hf hg
    have hsub : Iio t ∩ range ((↑) : ℚ → ℝ) ⊆ {s | f s = g s} := by
      rintro _ ⟨hs, ⟨s, rfl⟩⟩
      obtain ⟨value, hv⟩ := hratio s x hs
      have ha := ratio_limit_eq_busemann_of_subsequence z b t y s x X value lam hlam hv r hr hrvel
      have hb := ratio_limit_eq_busemann_of_subsequence z b t y s x X value mu hmu hv q hq hqvel
      exact Real.exp_injective (ha.symm.trans hb)
    have ht : t ∈ closure (Iio t) := by rw [closure_Iio]; exact le_rfl
    apply closure_minimal hsub hclosed
    have ht' := closure_mono (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) ht
    rwa [closure_closure] at ht'
  -- Spatial continuity extends the equality from rational x to every x.
  have hc (l : equalSignDomain b) :
      Continuous (fun x : ℝ => unsignedBusemann b l ((t, y), (t, x))) :=
    (unsignedBusemann b l).continuous.comp (by fun_prop)
  exact congrFun (Rat.denseRange_cast.equalizer (hc lam) (hc mu) (funext hrat))

-- The anchored growth error gives a slope after rebasing the profile at (t, y).
private theorem tendsto_busemann_profile_div
    (b : ContinuousCocycle) (lam t y : ℝ)
    (hadd : ∀ x : ℝ, b ((0, 0), (t, y)) + b ((t, y), (t, x)) = b ((0, 0), (t, x)))
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam t)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    Tendsto (fun n : ℕ => b ((t, y), (t, (n : ℝ) + 1)) / ((n : ℝ) + 1)) atTop (𝓝 lam) := by
  let x (n : ℕ) : ℝ := (n : ℝ) + 1
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hxTop : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let u (n : ℕ) : {x : ℝ // x ≠ 0} := ⟨x n, (hx n).ne'⟩
  have hu : Tendsto u atTop (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) :=
    tendsto_comap_iff.2 (hxTop.congr fun n => (abs_of_pos (hx n)).symm)
  have he : Tendsto (fun n => (busemannAnchoredSpatialGrowthError b lam t (u n)).toReal)
      atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      ((ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp hgrowth).comp hu
  have hp : Tendsto (fun n => b ((0, 0), (t, x n)) / x n) atTop (𝓝 lam) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine he.congr fun n => ?_
    have hid : b ((0, 0), (t, x n)) / x n - lam =
        (b ((0, 0), (t, x n)) - lam * x n) / x n := by
      rw [sub_div, mul_div_cancel_right₀ _ (hx n).ne']
    change (ENNReal.ofReal (|x n|⁻¹ * |b ((0, 0), (t, x n)) - lam * x n|)).toReal = _
    rw [ENNReal.toReal_ofReal (by positivity), Real.dist_eq, hid, abs_div, div_eq_inv_mul]
  -- The finite anchoring increment divided by x vanishes.
  have hc := (tendsto_inv_atTop_zero.comp hxTop).const_mul (b ((0, 0), (t, y)))
  have h := hp.sub hc
  rw [mul_zero, sub_zero] at h
  refine h.congr fun n => ?_
  change b ((0, 0), (t, x n)) / x n - b ((0, 0), (t, y)) * (x n)⁻¹ =
    b ((t, y), (t, x n)) / x n
  rw [← div_eq_mul_inv, ← sub_div, ← hadd, add_sub_cancel_left]

-- A velocity bracket attained arbitrarily far back yields a sequence of exact crossings.
private theorem exists_velocity_subsequence
    {t : ℝ} (X : BackwardPolymerPath t) (v : ℝ)
    (hlow : ∃ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t,
      X ⟨r.1, r.2.1⟩ / r.1 < v)
    (hhigh : ∃ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t,
      v < X ⟨r.1, r.2.1⟩ / r.1) :
    ∃ r : ℕ → BackwardPolymerTime t, Tendsto r atTop (backwardPolymerTimeFilter t) ∧
      Tendsto (fun n => X ⟨(r n).1, (r n).2.1⟩ / (r n).1) atTop (𝓝 v) := by
  have htime (R : ℝ) : ∀ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t, r.1 ≤ R :=
    tendsto_comap.eventually (eventually_le_atBot R)
  have hcross (n : ℕ) : ∃ r : BackwardPolymerTime t, r.1 ≤ -(n : ℝ) ∧
      X ⟨r.1, r.2.1⟩ / r.1 = v := by
    obtain ⟨a, ha, haTime⟩ := (hlow.and_eventually (htime (-(n : ℝ)))).exists
    obtain ⟨b, hb, hbTime⟩ := (hhigh.and_eventually (htime (-(n : ℝ)))).exists
    -- Work on the interval between the two early times, where r is negative.
    let I := [[a.1, b.1]]
    have hdom (r : I) : r.1 ≤ t ∧ r.1 < 0 :=
      ⟨r.2.2.trans (max_le a.2.1 b.2.1), r.2.2.trans_lt (max_lt a.2.2 b.2.2)⟩
    let f (r : I) := X ⟨r.1, (hdom r).1⟩ / r.1
    have hf : Continuous f :=
      (X.continuous.comp (continuous_subtype_val.subtype_mk _)).div
        continuous_subtype_val (fun r => (hdom r).2.ne)
    let a' : I := ⟨a.1, left_mem_uIcc⟩
    let b' : I := ⟨b.1, right_mem_uIcc⟩
    let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
    obtain ⟨r, _, hrv⟩ := isPreconnected_univ.intermediate_value
      (mem_univ a') (mem_univ b') hf.continuousOn (show v ∈ Icc (f a') (f b') from ⟨ha.le, hb.le⟩)
    exact ⟨⟨r.1, hdom r⟩, r.2.2.trans (max_le haTime hbTime), hrv⟩
  choose r hrTime hrValue using hcross
  refine ⟨r, tendsto_comap_iff.2 ?_, ?_⟩
  · exact tendsto_atBot_mono hrTime (tendsto_neg_atBot_iff.2 tendsto_natCast_atTop_atTop)
  · exact tendsto_const_nhds.congr (fun n => (hrValue n).symm)

-- Two rational upcrossing levels would give identical profiles with different slopes.
private theorem backward_polymer_extended_speed
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (t y : ℝ) (X : BackwardPolymerPath t)
    (hpoint : ∀ lam : ℚ, ∃ hlam : (lam : ℝ) ∈ equalSignDomain b,
      is_point_busemann_limit z b ⟨lam, hlam⟩)
    (hadd : ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      b lam sig ((0, 0), (t, y)) + b lam sig ((t, y), (t, x)) = b lam sig ((0, 0), (t, x)))
    (hgrowth : ∀ lam : ℝ, Tendsto (busemannAnchoredSpatialGrowthError (b lam .minus) lam t)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (hratio : ∀ s x : ℚ, (s : ℝ) < t → ∃ value : ℝ,
      is_polymer_ratio_limit z t y s x X value) :
    ∃ v : EReal, Tendsto (fun r : BackwardPolymerTime t => ((X ⟨r.1, r.2.1⟩ / r.1 : ℝ) : EReal))
      (backwardPolymerTimeFilter t) (𝓝 v) := by
  let u (r : BackwardPolymerTime t) : EReal := ((X ⟨r.1, r.2.1⟩ / r.1 : ℝ) : EReal)
  let D : Set EReal := range (fun a : ℚ => ((a : ℝ) : EReal))
  have hdense : Dense D := dense_of_exists_between fun _ _ h =>
    let ⟨a, ha, hb⟩ := EReal.exists_rat_btwn_of_lt h
    ⟨_, ⟨a, rfl⟩, ha, hb⟩
  change ∃ v, Tendsto u (backwardPolymerTimeFilter t) (𝓝 v)
  refine tendsto_of_no_upcrossings hdense ?_
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ hac ⟨hlo, hhi⟩
  have hac' : (a : ℝ) < (c : ℝ) := EReal.coe_lt_coe_iff.1 hac
  have hlo' : ∃ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t,
      X ⟨r.1, r.2.1⟩ / r.1 < (a : ℝ) :=
    hlo.mono fun _ h => EReal.coe_lt_coe_iff.1 h
  have hhi' : ∃ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t,
      (c : ℝ) < X ⟨r.1, r.2.1⟩ / r.1 :=
    hhi.mono fun _ h => EReal.coe_lt_coe_iff.1 h
  obtain ⟨r, hr, hrvel⟩ :=
    exists_velocity_subsequence X a hlo' (hhi'.mono fun _ h => hac'.trans h)
  obtain ⟨q, hq, hqvel⟩ :=
    exists_velocity_subsequence X c (hlo'.mono fun _ h => h.trans hac') hhi'
  obtain ⟨ha, hpa⟩ := hpoint (-a)
  obtain ⟨hc, hpc⟩ := hpoint (-c)
  have heq := busemann_profiles_eq_of_two_subsequences z b t y X ⟨_, ha⟩ ⟨_, hc⟩ hpa hpc
    hratio r q hr hq
    (by simpa only [Rat.cast_neg, neg_neg] using hrvel)
    (by simpa only [Rat.cast_neg, neg_neg] using hqvel)
  have hsa := tendsto_busemann_profile_div (b ((-a : ℚ) : ℝ) .minus) _ t y
    (hadd _ _) (hgrowth _)
  have hsc := tendsto_busemann_profile_div (b ((-c : ℚ) : ℝ) .minus) _ t y
    (hadd _ _) (hgrowth _)
  have he : ((-a : ℚ) : ℝ) = ((-c : ℚ) : ℝ) :=
    tendsto_nhds_unique (hsa.congr fun n : ℕ => congrArg (· / ((n : ℝ) + 1)) (heq _)) hsc
  exact hac'.ne (by simpa only [Rat.cast_neg, neg_inj] using he)

private def oneTimeMesh : PolymerDeviationMesh 1 :=
  ⟨fun i => i.1, by simp, fun _ _ h => Nat.cast_lt.mpr h⟩

private theorem oneTimeMesh_succ_zero : oneTimeMesh.1 (0 : Fin 1).succ = 1 := by
  norm_num [oneTimeMesh, Fin.succ]

-- The rate on the closed deviation event is bounded below by ε²/2.
private theorem one_time_ldp_eventually_le
    {t lam : ℝ} {Q : BackwardPolymerLaw t}
    (hldp : polymer_finite_dimensional_ldp t 1 oneTimeMesh lam Q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in polymerDeviationScaleFilter t 1 oneTimeMesh,
      Q.toMeasure {X | ε ≤ |polymerDeviationVector t 1 oneTimeMesh r X 0 + lam|} ≤
        ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * |r.1|)) := by
  let A : Set (Fin 1 → ℝ) := {u | ε ≤ |u 0 + lam|}
  have hA : IsClosed A :=
    isClosed_le continuous_const (((continuous_apply 0).add continuous_const).abs)
  have hrate (u : Fin 1 → ℝ) (hu : u ∈ A) :
      ε ^ 2 / 2 ≤ polymerDeviationRate 1 oneTimeMesh lam u := by
    have hsq := pow_le_pow_left₀ hε.le (show ε ≤ |u 0 + lam| from hu) 2
    rw [sq_abs] at hsq
    have hr : polymerDeviationRate 1 oneTimeMesh lam u = (u 0 + lam) ^ 2 / 2 := by
      norm_num [polymerDeviationRate, oneTimeMesh, Fin.sum_univ_one, Fin.succ, Fin.castSucc]
      ring
    rw [hr]
    linarith only [hsq]
  have hinf : ((ε ^ 2 / 2 : ℝ) : EReal) ≤
      ⨅ u ∈ A, (polymerDeviationRate 1 oneTimeMesh lam u : EReal) :=
    le_iInf₂ fun u hu => EReal.coe_le_coe_iff.2 (hrate u hu)
  have hlog := (hldp.2 A hA).trans (EReal.neg_le_neg_iff.2 hinf)
  have hlt : limsup (fun r => polymerDeviationLogProbability t 1 oneTimeMesh r Q A)
      (polymerDeviationScaleFilter t 1 oneTimeMesh) < ((-(ε ^ 2 / 4) : ℝ) : EReal) := by
    refine hlog.trans_lt ?_
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    nlinarith only [sq_pos_of_pos hε]
  filter_upwards [eventually_lt_of_limsup_lt hlt] with r hr
  -- Undo the positive scaling of the log probability and transport back to Q.
  have hrpos : 0 < |r.1| := abs_pos.mpr r.2.1.ne
  have hmul := mul_le_mul_of_nonneg_left hr.le
    (EReal.coe_nonneg.2 hrpos.le : 0 ≤ ((|r.1| : ℝ) : EReal))
  rw [polymerDeviationLogProbability, ← mul_assoc, ← EReal.coe_mul,
    mul_inv_cancel₀ hrpos.ne', EReal.coe_one, one_mul, ← EReal.coe_mul, mul_comm |r.1|] at hmul
  have heval : Continuous (polymerDeviationVector t 1 oneTimeMesh r) := by
    unfold polymerDeviationVector
    exact continuous_pi fun i => (continuous_eval_const _).div_const _
  have hprob := Q.map_apply' heval.measurable.aemeasurable hA.measurableSet
  change (polymerDeviationLaw t 1 oneTimeMesh r Q).toMeasure A = _ at hprob
  change Q.toMeasure (polymerDeviationVector t 1 oneTimeMesh r ⁻¹' A) ≤ _
  rw [← hprob, ← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  exact hmul

private noncomputable def oneTimeScale (t : ℝ) (n : ℕ) : PolymerDeviationScale t 1 oneTimeMesh :=
  ⟨-((n : ℝ) + (Nat.ceil |t| : ℝ) + 1), neg_lt_zero.mpr (by positivity), by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [oneTimeMesh_succ_zero, one_mul]
    linarith [Nat.le_ceil |t|, neg_abs_le t, Nat.cast_nonneg (α := ℝ) n]⟩

private noncomputable def integerBackwardTime (t : ℝ) (n : ℕ) : BackwardPolymerTime t :=
  ⟨(oneTimeScale t n).1, by
    simpa only [oneTimeMesh_succ_zero, one_mul] using (oneTimeScale t n).2.2 0,
    (oneTimeScale t n).2.1⟩

private theorem tendsto_oneTimeScale_val (t : ℝ) :
    Tendsto (fun n => (oneTimeScale t n).1) atTop atBot := by
  change Tendsto (fun n : ℕ => -((n : ℝ) + (Nat.ceil |t| : ℝ) + 1)) atTop atBot
  exact tendsto_neg_atBot_iff.2
    (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

-- The one-time LDP and Borel–Cantelli give the finite speed along cofinal integer times.
private theorem ae_integer_backward_polymer_speed
    {t lam : ℝ} {Q : BackwardPolymerLaw t}
    (hldp : polymer_finite_dimensional_ldp t 1 oneTimeMesh lam Q) :
    ∀ᵐ X ∂Q.toMeasure, Tendsto
      (fun n => X ⟨(integerBackwardTime t n).1, (integerBackwardTime t n).2.1⟩ /
        (integerBackwardTime t n).1) atTop (𝓝 (-lam)) := by
  have ht : Tendsto (oneTimeScale t) atTop (polymerDeviationScaleFilter t 1 oneTimeMesh) :=
    tendsto_comap_iff.2 (tendsto_oneTimeScale_val t)
  have hε (ε : ℝ) (hε : 0 < ε) : ∀ᵐ X ∂Q.toMeasure, ∀ᶠ n in atTop,
      |polymerDeviationVector t 1 oneTimeMesh (oneTimeScale t n) X 0 + lam| < ε := by
    let S (n : ℕ) := {X | ε ≤ |polymerDeviationVector t 1 oneTimeMesh (oneTimeScale t n) X 0 + lam|}
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (one_time_ldp_eventually_le hldp ε hε))
    have hc : -(ε ^ 2 / 4) < 0 := neg_lt_zero.mpr (by positivity)
    have hn (n : ℕ) : (n : ℝ) ≤ |(oneTimeScale t (n + N)).1| := by
      change (n : ℝ) ≤ |-(((n + N : ℕ) : ℝ) + (Nat.ceil |t| : ℝ) + 1)|
      rw [abs_neg, abs_of_nonneg (by positivity), Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) (Nat.ceil |t|)]
    have hsum : (∑' n, Q.toMeasure (S (n + N))) ≠ ∞ := by
      refine ne_top_of_le_ne_top ((Real.summable_exp_nat_mul_iff.mpr hc).tsum_ofReal_ne_top) ?_
      refine ENNReal.tsum_le_tsum fun n => (hN (n + N) (by omega)).trans ?_
      rw [mul_comm (-(ε ^ 2 / 4))]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (hn n) hc.le))
    filter_upwards [ae_eventually_notMem hsum] with X hX
    obtain ⟨M, hM⟩ := eventually_atTop.1 hX
    refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
    have hm := hM (n - N) (by omega)
    rw [Nat.sub_add_cancel (show N ≤ n by omega)] at hm
    exact lt_of_not_ge hm
  -- Countably many positive tolerances suffice for the real limit.
  have hall : ∀ᵐ X ∂Q.toMeasure, ∀ ε : {q : ℚ // 0 < q}, ∀ᶠ n in atTop,
      |polymerDeviationVector t 1 oneTimeMesh (oneTimeScale t n) X 0 + lam| < (ε.1 : ℝ) :=
    ae_all_iff.2 fun ε => hε ε.1 (by exact_mod_cast ε.2)
  filter_upwards [hall] with X hX
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn he
  filter_upwards [hX ⟨q, by exact_mod_cast hq⟩] with n hn
  have hv : polymerDeviationVector t 1 oneTimeMesh (oneTimeScale t n) X 0 =
      X ⟨(integerBackwardTime t n).1, (integerBackwardTime t n).2.1⟩ /
        (integerBackwardTime t n).1 := by
    simp only [polymerDeviationVector, integerBackwardTime, oneTimeMesh_succ_zero, one_mul]
  rw [hv] at hn
  simpa only [Real.dist_eq, sub_neg_eq_add] using hn.trans hqε

set_option linter.unusedVariables false in
/-- The quenched path speed in `Q-LLN` follows from the ratio limit
`backward_polymer_ratio_limit_provider` (`KM-PROVE-MAIN-BACKWARD-RATIO`, `eq:polyMG`),
the finite-dimensional large-deviation principle `backward_polymer_finite_dimensional_ldp_provider`
(`KM-PROVE-MAIN-BACKWARD-LDP`, `Q-LDP`). The point-limit input
`point_busemann_limits_provider` supplies `eq:buslim`, and
`original_busemann_properties_provider` supplies cocycle additivity `Bproc.b`.
The one-time concentration argument derives the `LLN-probab` conclusion from
`Q-LDP`; the spatial slope separation uses
`busemann_anchored_spatial_growth_provider` (`KM-PROVE-MAIN-SPATIAL-GROWTH`,
`bus:exp'`). -/
theorem backward_polymer_speed_provider_of_deps
    (h_backward_polymer_ratio_limit_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B),
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          ∀ (t y lam : ℝ) (sig : BusemannSign) (s x : ℝ), s ≤ t →
            ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              ∀ᵐ X ∂Q.toMeasure, ∃ value : ℝ,
                is_polymer_ratio_limit (Z ω) t y s x X value)
    (h_backward_polymer_finite_dimensional_ldp_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B),
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          ∀ (t y lam : ℝ) (sig : BusemannSign) (k : ℕ) (τ : PolymerDeviationMesh k)
            (Q : BackwardPolymerLaw t),
            is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              polymer_finite_dimensional_ldp t k τ lam Q)
    (h_busemann_anchored_spatial_growth_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B),
        ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
          ∀ (t lam : ℝ) (sig : BusemannSign),
            Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
              (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1 := by
  classical
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Intersect environment events before choosing the root, direction, sign or law.
  obtain ⟨Er, hErm, hEr, hratio⟩ := h_backward_polymer_ratio_limit_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨El, hElm, hEl, hldp⟩ :=
    h_backward_polymer_finite_dimensional_ldp_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Ep, hEpm, hEp, hpoint⟩ := point_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨_, hagree, _, Eb, hEbm, hEb, hb⟩ :=
    original_busemann_properties_provider ι P W hW hrecall Z hZ B hB
  have haq : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ lam : ℚ, (lam : ℝ) ∈ equalSignDomain (B ω) :=
    ae_all_iff.2 fun lam => hagree lam
  have hgrowth := h_busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB
  have hall : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      (ω ∈ Er ∧ ω ∈ El ∧ ω ∈ Ep ∧ ω ∈ Eb) ∧
      (∀ lam : ℚ, (lam : ℝ) ∈ equalSignDomain (B ω)) ∧
      ∀ (t lam : ℝ) (sig : BusemannSign),
        Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
          (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) := by
    filter_upwards [(mem_ae_iff_prob_eq_one hErm).2 hEr, (mem_ae_iff_prob_eq_one hElm).2 hEl,
      (mem_ae_iff_prob_eq_one hEpm).2 hEp, (mem_ae_iff_prob_eq_one hEbm).2 hEb, haq, hgrowth]
      with ω hr hl hp hb hq hg
    exact ⟨⟨hr, hl, hp, hb⟩, hq, hg⟩
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).2 hNzero, ?_⟩
  intro ω hω t y lam sig Q hQ
  obtain ⟨⟨hr, hl, hp, hc⟩, hs, hg⟩ := Classical.byContradiction (fun hn => hω (hNsub hn))
  have hpoint' (a : ℚ) : ∃ ha : (a : ℝ) ∈ equalSignDomain (B ω),
      is_point_busemann_limit (Z ω) (B ω) ⟨a, ha⟩ := by
    apply (hpoint ω hp).2 a
    rintro ⟨s, x, t', y', hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t', y'))) (hs a))
  -- The ratio limits and integer concentration are for the same characterized path law Q.
  have hrat : ∀ᵐ X ∂Q.toMeasure, ∀ s x : ℚ, (s : ℝ) < t → ∃ value : ℝ,
      is_polymer_ratio_limit (Z ω) t y s x X value := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun x => ?_
    by_cases hst : (s : ℝ) < t
    · exact (hratio ω hr t y lam sig s x hst.le Q hQ).mono (fun _ hx _ => hx)
    · exact Eventually.of_forall fun _ h => (hst h).elim
  have hint := ae_integer_backward_polymer_speed (hldp ω hl t y lam sig 1 oneTimeMesh Q hQ)
  have hspeed : ∀ᵐ X ∂Q.toMeasure, has_backward_polymer_speed t X (-lam) := by
    filter_upwards [hrat, hint] with X hXratio hXint
    obtain ⟨v, hv⟩ := backward_polymer_extended_speed (Z ω) (B ω) t y X hpoint'
      (fun l s x => (hb ω hc).2.2.1 l s 0 0 t y t x) (fun l => hg t l .minus) hXratio
    -- Uniqueness of the limit along the cofinal integer times identifies the extended speed.
    have ht : Tendsto (integerBackwardTime t) atTop (backwardPolymerTimeFilter t) :=
      tendsto_comap_iff.2 (tendsto_oneTimeScale_val t)
    have he := tendsto_nhds_unique (hv.comp ht) (EReal.tendsto_coe.2 hXint)
    rw [he] at hv
    exact EReal.tendsto_coe.1 hv
  obtain ⟨M, hMsub, hMm, hMzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hspeed)
  refine le_antisymm prob_le_one ?_
  rw [← (prob_compl_eq_one_iff hMm).2 hMzero]
  exact measure_mono fun X hX => Classical.byContradiction (fun hn => hX (hMsub hn))

/-- The quenched path speed in `Q-LLN`, from the ratio limit (`eq:polyMG`),
finite-dimensional large deviations (`Q-LDP`), and anchored spatial growth
(`bus:exp'`) established by the corresponding providers. -/
theorem backward_polymer_speed_provider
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1 := by
  exact backward_polymer_speed_provider_of_deps
    backward_polymer_ratio_limit_provider
    backward_polymer_finite_dimensional_ldp_provider
    busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity
end
