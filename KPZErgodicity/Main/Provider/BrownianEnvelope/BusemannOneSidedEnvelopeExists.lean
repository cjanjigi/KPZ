module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Frozen.Main.BrownianEnvelope.BusemannOneSidedEnvelope
public import PathLaws.Brownian.LinearBoundary
public import PathLaws.Brownian.MeasureTransport
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

-- Fixed spatial evaluations are measurable in the signed cocycle sigma algebra.
private theorem measurable_busemann_spatial_eval {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → SignedCocycle) (hB : @Measurable Ω _ inferInstance signedCocycleSigma B)
    (lam : ℝ) (sig : BusemannSign) (y : ℝ) :
    Measurable (fun ω => B ω lam sig ((0, 0), (0, y))) := by
  have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam sig) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
  exact (ContinuousMap.measurable_eval _).comp (hev.comp hB)

/-- The centered fixed-slope spatial Busemann section is Brownian, as used in
`lm:bb535`, by the spatial law in `original_busemann_properties_provider`. -/
private theorem busemann_centered_section_isBrownianReal
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) (sig : BusemannSign) :
    @IsBrownianReal HermiteSobolev.HDual (HermiteSobolev.completedSigma P.1)
      (fun t ω => B ω lam sig ((0, 0), (0, t)) - lam * t)
      (HermiteSobolev.completedMeasure P.1) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  obtain ⟨BM, ⟨hprob, hBM⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hprob
  have hstd : PathLaws.IsTwoSidedBrownianReal (fun f : C(ℝ, ℝ) => f) BM :=
    (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM id).2 hBM
  -- Take the spatial section through zero and subtract the deterministic drift.
  let F : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun f =>
    ⟨fun y => f (0, y) - lam * y, by fun_prop⟩
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    exact (ContinuousMap.measurable_eval (0, y)).sub measurable_const
  -- On the Brownian side this recovers the original path, which starts at zero.
  have hsection : PathLaws.IsTwoSidedBrownianReal
      (fun f => F (brownianSpatialIncrements f lam)) BM := by
    apply hstd.congr_paths
    have hzero : ∀ᵐ f ∂BM, f 0 = 0 := hstd.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [hzero] with f hf
    ext y
    simp [F, brownianSpatialIncrements, hf]
  -- Transfer the centered path law and take its nonnegative-time half.
  have hlaw := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.1
    0 lam sig BM hBM
  exact (hsection.of_identDistrib (hlaw.comp hF).symm).1

/-- The fixed-slope boundary estimate in `lm:bb535`, obtained from
`PathLaws.IsBrownianReal.measure_exists_abs_ge_linear_boundary`. -/
private theorem busemann_measure_exists_abs_ge_linear_boundary
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) (sig : BusemannSign)
    {a : ℝ} (ha : 0 < a) :
    HermiteSobolev.completedMeasure P.1
      {ω | ∃ t : ℝ≥0, 1 + a * (t : ℝ) ≤ |B ω lam sig ((0, 0), (0, t)) - lam * t|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * a * 1)) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hm (t : ℝ≥0) : StronglyMeasurable
      (fun ω => B ω lam sig ((0, 0), (0, t)) - lam * t) := by
    exact ((measurable_busemann_spatial_eval B hB.1 lam sig t).sub
      measurable_const).stronglyMeasurable
  exact PathLaws.IsBrownianReal.measure_exists_abs_ge_linear_boundary
    (busemann_centered_section_isBrownianReal ι P W hW hrecall Z hZ B hB lam sig) hm ha 1

/-- The integer-slope bounds hold eventually almost surely, by the summable
boundary estimate and Borel–Cantelli in `lm:bb535`. -/
private theorem busemann_integer_envelope_eventually
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (sig : BusemannSign) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
        |B ω ((n : ℝ) + 3) sig ((0, 0), (0, y)) - ((n : ℝ) + 3) * y| ≤
          1 + Real.log ((n : ℝ) + 2) * y := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let E (n : ℕ) : Set HermiteSobolev.HDual :=
    {ω | ∃ t : ℝ≥0, 1 + Real.log ((n : ℝ) + 2) * (t : ℝ) ≤
      |B ω ((n : ℝ) + 3) sig ((0, 0), (0, t)) - ((n : ℝ) + 3) * t|}
  -- Start at slope 3, so the crossing slopes are positive and yield an inverse-square sum.
  have hsum : Summable (fun n : ℕ => 2 * (1 / (((n : ℝ) + 2) ^ 2))) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (2 : ℝ)
    have h' := (summable_nat_add_iff 2).2 h
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h'
  have hbound (n : ℕ) : (HermiteSobolev.completedMeasure P.1) (E n) ≤
      ENNReal.ofReal (2 * (1 / (((n : ℝ) + 2) ^ 2))) := by
    have hp : 1 < (n : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have hl : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos hp
    have hexp : Real.exp (-2 * Real.log ((n : ℝ) + 2) * 1) =
        1 / (((n : ℝ) + 2) ^ 2) := by
      rw [mul_one, neg_mul, Real.exp_neg, ← Nat.cast_two, Real.exp_nat_mul,
        Real.exp_log (by positivity), one_div]
    simpa only [E, hexp] using
      busemann_measure_exists_abs_ge_linear_boundary ι P W hW hrecall Z hZ B hB
        ((n : ℝ) + 3) sig hl
  -- Borel–Cantelli leaves only finitely many integer slopes with a crossing.
  have hfinite : (∑' n, (HermiteSobolev.completedMeasure P.1) (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro y hy
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  apply hn
  exact ⟨⟨y, hy⟩, h⟩

/-- The interpolation estimate in `lm:bb535`: bounds at two slopes at most
one apart and order between them give the logarithmic bound at an intermediate
slope. -/
private theorem busemann_envelope_interpolate
    (a b lam y x xa xb alpha : ℝ) (hy : 0 ≤ y)
    (ha : a ≤ lam) (hb : lam ≤ b) (hgap : b - a ≤ 1)
    (halpha : alpha ≤ Real.log lam) (hax : xa ≤ x) (hxb : x ≤ xb)
    (hleft : |xa - a * y| ≤ 1 + alpha * y)
    (hright : |xb - b * y| ≤ 1 + alpha * y) :
    |x - lam * y| ≤ 1 + (Real.log lam + 1) * y := by
  -- Compare the linear terms using nonnegativity of the spatial coordinate.
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) hy
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) hy
  have h₃ := mul_nonneg (sub_nonneg.mpr halpha) hy
  have h₄ := mul_nonneg (sub_nonneg.mpr hgap) hy
  rw [abs_le] at hleft hright ⊢
  constructor
  · nlinarith only [hleft.1, hax, h₂, h₃, h₄]
  · nlinarith only [hright.2, hxb, h₁, h₃, h₄]

-- The least acceptable rank is measurable from the tests at each fixed rank.
private theorem exists_measurable_first_rank {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Good : Ω → ℕ → Prop}
    (hGood : ∀ k, MeasurableSet {ω | Good ω k})
    (hae : ∀ᵐ ω ∂μ, ∃ k, Good ω k) :
    ∃ N : Ω → ℕ, Measurable N ∧ ∀ᵐ ω ∂μ, Good ω (N ω) := by
  classical
  have hExists : MeasurableSet {ω | ∃ k, Good ω k} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hGood
  -- Rank zero supplies a value on samples where every rank fails.
  let test (ω : Ω) (k : ℕ) := Good ω k ∨ (k = 0 ∧ ¬ ∃ j, Good ω j)
  have hex (ω : Ω) : ∃ k, test ω k := by
    by_cases h : ∃ k, Good ω k
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  refine ⟨fun ω => Nat.find (hex ω), measurable_find hex ?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · simpa only [test, hk, true_and, Set.ofPred_or, Set.compl_ofPred] using
        (hGood k).union hExists.compl
    · simpa only [test, hk, false_and, or_false] using hGood k
  · filter_upwards [hae] with ω hω
    rcases Nat.find_spec (hex ω) with h | ⟨_, h⟩
    · exact h
    · exact (h hω).elim

-- Continuity extends the rational tests to the whole nonnegative half-line.
private theorem busemann_envelope_of_rat (b : SignedCocycle) (lam alpha : ℝ)
    (h : ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      |b lam .minus ((0, 0), (0, (q.1 : ℝ))) - lam * (q.1 : ℝ)| ≤
        1 + alpha * (q.1 : ℝ)) :
    ∀ y : ℝ, 0 ≤ y →
      |b lam .minus ((0, 0), (0, y)) - lam * y| ≤ 1 + alpha * y := by
  intro y hy
  obtain ⟨q, _, hqy, hq⟩ := Real.exists_seq_rat_strictAnti_tendsto y
  have hleft : Continuous (fun z : ℝ => |b lam .minus ((0, 0), (0, z)) - lam * z|) := by
    exact (((b lam .minus).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
        (continuous_const.mul continuous_id)).abs
  have hright : Continuous (fun z : ℝ => 1 + alpha * z) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact le_of_tendsto_of_tendsto' ((hleft.tendsto y).comp hq) ((hright.tendsto y).comp hq)
    (fun n => h ⟨q n, hy.trans (hqy n).le⟩)

/-- In `lm:bb535`, one measurable positive cutoff gives the logarithmic
bound `bb535` simultaneously for both signs and all nonnegative positions. -/
theorem busemann_one_sided_envelope_exists_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ lam0 : HermiteSobolev.HDual → {lam0 : ℝ // 0 < lam0},
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance lam0 ∧
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        busemann_one_sided_envelope (B ω) (lam0 ω) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Select the first rank from which all rational spatial tests pass at every integer slope.
  let Good (ω : HermiteSobolev.HDual) (k : ℕ) :=
    ∀ n : ℕ, k ≤ n → ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      |B ω ((n : ℝ) + 3) .minus ((0, 0), (0, (q.1 : ℝ))) - ((n : ℝ) + 3) * (q.1 : ℝ)| ≤
        1 + Real.log ((n : ℝ) + 2) * (q.1 : ℝ)
  have hGood (k : ℕ) : MeasurableSet {ω | Good ω k} := by
    simp only [Good, Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun q => ?_
    exact measurableSet_le
      (((measurable_busemann_spatial_eval B hB.1 _ _ _).sub measurable_const).abs)
      measurable_const
  have hae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∃ k, Good ω k := by
    filter_upwards [busemann_integer_envelope_eventually ι P W hW hrecall Z hZ B hB .minus]
      with ω hω
    obtain ⟨k, hk⟩ := eventually_atTop.mp hω
    exact ⟨k, fun n hn q => hk n hn q.1 q.property⟩
  obtain ⟨N, hN, hNG⟩ := exists_measurable_first_rank hGood hae
  refine ⟨fun ω => ⟨(N ω : ℝ) + 3, by positivity⟩, ?_, ?_⟩
  · have hcast : Measurable (fun n : ℕ => (n : ℝ)) :=
      measurable_of_countable _
    exact ((hcast.comp hN).add measurable_const).subtype_mk
  -- Work on one event with integer sign agreement, signed order, and additivity.
  have hprops := original_busemann_properties_provider ι P W hW hrecall Z hZ B hB
  have hsign : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ n : ℕ, (n : ℝ) + 3 ∈ equalSignDomain (B ω) :=
    ae_all_iff.mpr fun n => hprops.2.1 ((n : ℝ) + 3)
  obtain ⟨E, hEm, hE, hpath⟩ := hprops.2.2.2
  have hEae := (mem_ae_iff_prob_eq_one hEm).2 hE
  filter_upwards [hNG, hsign, hEae] with ω hω hsignω hEω
  have horder := (hpath ω hEω).2.1
  have hadd := (hpath ω hEω).2.2.1
  intro lam hlam sig y hy
  change (N ω : ℝ) + 3 ≤ lam at hlam
  obtain rfl | hy := hy.eq_or_lt
  · -- The diagonal cocycle increment vanishes.
    have hz : B ω lam sig ((0, 0), (0, 0)) = 0 := by
      linarith only [hadd lam sig 0 0 0 0 0 0]
    simp [hz]
  -- Recover the real spatial bounds at the two adjacent integer slopes.
  let n := ⌊lam - 3⌋₊
  have hn : N ω ≤ n := Nat.le_floor (show (N ω : ℝ) ≤ lam - 3 by linarith)
  have ha : (n : ℝ) + 3 ≤ lam := by
    have hnonneg : 0 ≤ lam - 3 := by
      have := Nat.cast_nonneg (α := ℝ) (N ω)
      linarith
    have h := Nat.floor_le hnonneg
    change (n : ℝ) ≤ lam - 3 at h
    linarith
  have hb : lam < ((n + 1 : ℕ) : ℝ) + 3 := by
    have h := Nat.lt_floor_add_one (lam - 3)
    change lam - 3 < (n : ℝ) + 1 at h
    rw [Nat.cast_succ]
    linarith
  have hlog : Real.log ((n : ℝ) + 3) ≤ Real.log lam :=
    Real.log_le_log (by positivity) ha
  have hlog' : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hleft := busemann_envelope_of_rat (B ω) ((n : ℝ) + 3) (Real.log ((n : ℝ) + 2))
    (hω n hn) y hy.le
  have hright := busemann_envelope_of_rat (B ω) (((n + 1 : ℕ) : ℝ) + 3)
    (Real.log (((n + 1 : ℕ) : ℝ) + 2)) (hω (n + 1) (hn.trans (Nat.le_succ n))) y hy.le
  have hsucc : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by
    rw [Nat.cast_succ]
    ring
  rw [hsucc] at hright
  -- At an integer slope, use its bound for both signs by sign agreement.
  obtain heq | hlt := ha.eq_or_lt
  · rw [← heq]
    have hs : B ω ((n : ℝ) + 3) .minus = B ω ((n : ℝ) + 3) .plus := hsignω n
    have hbound : |B ω ((n : ℝ) + 3) .minus ((0, 0), (0, y)) - ((n : ℝ) + 3) * y| ≤
        1 + (Real.log ((n : ℝ) + 3) + 1) * y :=
      hleft.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hy.le) 1)
    cases sig
    · exact hbound
    · rwa [hs] at hbound
  -- Between consecutive integers, apply the signed order and the gap-one estimate.
  have hlo := horder 0 0 y ((n : ℝ) + 3) lam hy hlt
  have hhi := horder 0 0 y lam (((n + 1 : ℕ) : ℝ) + 3) hy hb
  have hl : B ω ((n : ℝ) + 3) .minus ((0, 0), (0, y)) ≤ B ω lam sig ((0, 0), (0, y)) := by
    have h := hlo.1.trans hlo.2.1
    cases sig
    · exact h
    · exact h.trans hlo.2.2.1
  have hr : B ω lam sig ((0, 0), (0, y)) ≤
      B ω (((n + 1 : ℕ) : ℝ) + 3) .minus ((0, 0), (0, y)) := by
    cases sig
    · exact hhi.1.trans hhi.2.1
    · exact hhi.2.1
  exact busemann_envelope_interpolate _ _ lam y _ _ _ (Real.log ((n : ℝ) + 3))
    hy.le ha hb.le (by rw [Nat.cast_succ]; linarith) hlog hl hr
    (hleft.trans (add_le_add_right (mul_le_mul_of_nonneg_right hlog' hy.le) 1)) hright

end KPZErgodicity

end
