module

public import PathLaws.LastPassage.AirySheetBrownianJointReadout
import PathLaws.LastPassage.RescaledMelonUniformMaxHeight
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace PathLaws.DL

/-- The inverse-clock jump readout is monotone in both physical endpoints,
by `extremalOptimizer_mono` (DOV L:mono-path). -/
private theorem sheetMelonJumpAt_mono {n : ℕ} (w : Fin (n + 1) → NonnegativePath)
    (a b : TimeInterval) (ha : 0 ≤ a.val.1) (hb : 0 ≤ b.val.1)
    (h₁ : a.val.1 ≤ b.val.1) (h₂ : a.val.2 ≤ b.val.2) (j : Fin n) :
    sheetMelonJumpAt w a ha j ≤ sheetMelonJumpAt w b hb j := by
  have h := (extremalOptimizer_mono (sheetMelonRows w) a b h₁ h₂).2 j.rev
  unfold sheetMelonJumpAt airySheetClockInverse
  apply div_le_div_of_nonneg_right (sub_le_sub_right h 1)
  positivity

/-- A bounded source and terminal window is eventually physically ordered,
by `rescaledMelonTime_eventually_pos_at`. -/
private theorem airySheetPhysicalStart_eventually_le_window (X Y : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x y : ℝ, x ≤ X → Y ≤ y →
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y := by
  filter_upwards [rescaledMelonTime_eventually_pos_at (Y - X)] with n hn x y hx hy
  have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  dsimp [airySheetPhysicalStart, rescaledMelonTime] at hn ⊢
  push_cast at hn ⊢ hp
  nlinarith

/-- A deviation between two ordered jumps forces a deviation at one endpoint
when the two endpoint centerings are close (DOV E:xyKxyK). -/
private theorem melon_jump_deviation_at_corner (zlo z zhi c clo chi r : ℝ)
    (hzlo : zlo ≤ z) (hzhi : z ≤ zhi)
    (hclo : |c - clo| < r) (hchi : |c - chi| < r)
    (hfar : 2 * r < |z + c|) :
    r < |zlo + clo| ∨ r < |zhi + chi| := by
  by_contra h
  push Not at h
  have hlo := abs_le.mp h.1
  have hhi := abs_le.mp h.2
  have hc₁ := abs_lt.mp hclo
  have hc₂ := abs_lt.mp hchi
  have habs : |z + c| ≤ 2 * r := by
    apply abs_le.mpr
    constructor <;> linarith
  exact (not_lt_of_ge habs) hfar

/-- The centering in DOV E:xyKxyK admits a finite interval cover with small oscillation. -/
private theorem melon_centering_compact_grid {a b : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (ℝ × ℝ),
      (∀ p ∈ t, p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b) ∧
      ∀ x ∈ Icc a b, ∃ p ∈ t, p.1 ≤ x ∧ x ≤ p.2 ∧
        |1 / Real.sqrt (2 * x) - 1 / Real.sqrt (2 * p.1)| < ε ∧
        |1 / Real.sqrt (2 * x) - 1 / Real.sqrt (2 * p.2)| < ε := by
  classical
  -- Choose a radius from uniform continuity on the whole positive source interval.
  have hc : ContinuousOn (fun x : ℝ => 1 / Real.sqrt (2 * x)) (Icc a b) := by
    intro x hx
    have hx' : 0 < x := ha.trans_le hx.1
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := positivity)
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  -- Cover the source interval by finitely many balls and clip their endpoints to it.
  obtain ⟨s, hs, hcover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun z : ℝ => Metric.ball z (δ / 2))
    (fun z _ => Metric.ball_mem_nhds z (half_pos hδ))
  let endpoints (z : ℝ) := (max a (z - δ / 2), min b (z + δ / 2))
  have hends (z : ℝ) (hz : z ∈ Icc a b) :
      (endpoints z).1 ∈ Icc a b ∧ (endpoints z).2 ∈ Icc a b := by
    have hδ' := (half_pos hδ).le
    exact ⟨⟨le_max_left _ _, max_le (hz.1.trans hz.2) (by linarith [hz.2])⟩,
      ⟨le_min (hz.1.trans hz.2) (by linarith [hz.1]), min_le_left _ _⟩⟩
  refine ⟨s.image endpoints, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact hends z (hs z hz)
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨hl, hr⟩ := hends z (hs z hz)
    have hdist : |x - z| < δ / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hxz
    have hxl : (endpoints z).1 ≤ x :=
      max_le hx.1 (by linarith [(abs_lt.mp hdist).1])
    have hxr : x ≤ (endpoints z).2 :=
      le_min hx.2 (by linarith [(abs_lt.mp hdist).2])
    refine ⟨endpoints z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, hxl, hxr, ?_, ?_⟩
    · have hzlo : z - δ / 2 ≤ (endpoints z).1 := le_max_right _ _
      have hnear : dist x (endpoints z).1 < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxl)]
        linarith [(abs_lt.mp hdist).2]
      simpa only [Real.dist_eq] using hosc x hx (endpoints z).1 hl hnear
    · have hzhi : (endpoints z).2 ≤ z + δ / 2 := min_le_right _ _
      have hnear : dist x (endpoints z).2 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxr)]
        linarith [(abs_lt.mp hdist).1]
      simpa only [Real.dist_eq] using hosc x hx (endpoints z).2 hr hnear

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" : term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (by
            have h : 0 < $x := $hx
            unfold airySheetPhysicalStart
            positivity) ⟨$j, hj⟩
      else 0
    else 0)

/-- Within valid physical windows, the literal jump readout is monotone in
both rescaled endpoints, by DOV L:mono-path. -/
private theorem realJump_mono {n j : ℕ} (B : SheetBrownianEnvironment) (hj : j < n)
    {x x' y y' : ℝ} (hx : 0 < x) (hx' : 0 < x') (hxx : x ≤ x') (hyy : y ≤ y')
    (hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y)
    (hg' : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x' ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y') :
    realJump(n, B, j, x, y, hx) ≤ realJump(n, B, j, x', y', hx') := by
  simp only [dite_eq_left hj, dite_eq_left hg, dite_eq_left hg']
  apply sheetMelonJumpAt_mono
  · dsimp [airySheetPhysicalStart]
    have hpow : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    gcongr
  · exact (rescaledMelonTime_strictMono _).monotone hyy

/-- The guarded pointwise readout is measurable by `measurable_sheetMelonJumpAt`. -/
private theorem measurable_realJump (n j : ℕ) (x y : ℝ) (hx : 0 < x) :
    Measurable (fun B : SheetBrownianEnvironment => realJump(n, B, j, x, y, hx)) := by
  by_cases hj : j < n
  · by_cases hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y
    · simp only [dite_eq_left hj, dite_eq_left hg]
      have ha : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x := by
        unfold airySheetPhysicalStart
        positivity
      exact (measurable_sheetMelonJumpAt _ ha _).comp (continuous_sheetBrownianMelon n).measurable
    · simp only [dite_eq_left hj, dite_eq_right hg]
      exact measurable_const
  · simp only [dite_eq_right hj]
    exact measurable_const

/-- The rank-dependent center difference is the oscillation times the rank scale. -/
private theorem melon_centering_diff {k x x' : ℝ} (hk : 0 ≤ k) :
    |Real.sqrt (k / (2 * x)) - Real.sqrt (k / (2 * x'))| =
      Real.sqrt k * |1 / Real.sqrt (2 * x) - 1 / Real.sqrt (2 * x')| := by
  rw [Real.sqrt_div hk (2 * x), Real.sqrt_div hk (2 * x')]
  simp only [div_eq_mul_inv, one_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg k)]

/-- Two tail suprema can be compared on the tail starting at the larger index. -/
private theorem ennreal_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  simp only [limsup_eq_iInf_iSup_of_nat]
  apply ENNReal.le_iInf_add_iInf
  intro a b
  refine (iInf_le _ (max a b)).trans (iSup₂_le fun n hn => ?_)
  exact add_le_add
    (le_iSup₂_of_le n ((le_max_left a b).trans hn) le_rfl)
    (le_iSup₂_of_le n ((le_max_right a b).trans hn) le_rfl)

/-- The limsup of a finite sum of nonnegative sequences is bounded by the sum of limsups. -/
private theorem limsup_finset_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    limsup (fun n => ∑ i ∈ s, u i n) atTop ≤ ∑ i ∈ s, limsup (u i) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ennreal_limsup_add_le (u i) (fun n => ∑ l ∈ s, u l n)).trans (add_le_add le_rfl ih)

section BrownianEnvironment

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV L:zk-unif-bound, E:xyKxyK gives compact-window localization. The measure
of the guarded existential event is its outer probability. This core assumes
`brownian_melon_jump_pointwise_summable` from DL-PROVE-DOV-MELON-JUMP-POINTWISE. -/
theorem brownian_melon_jump_compact_summable_of_deps
    (h_brownian_melon_jump_pointwise_summable :
      ∀ (_hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
        (_hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
        (x : ℝ) (hx : 0 < x) (y : ℝ) (ε : ℝ) (_hε : 0 < ε),
        (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
          β.toMeasure {B | ε * Real.sqrt (j + 1) <
            |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.1) (ε : ℝ) (hε : 0 < ε) :
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      β.toMeasure {B | ∃ (p : K),
        ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, p.val.1, p.val.2, hpos p.val p.property) +
            Real.sqrt ((j + 1) / (2 * p.val.1))|}) atTop) ≠ ∞ := by
  classical
  by_cases hne : K.Nonempty
  swap
  · obtain rfl := Set.not_nonempty_iff_eq_empty.mp hne
    simp
  -- Enclose the compact set in a rectangle using the extrema of its projections.
  obtain ⟨a, ha⟩ := (hK.image continuous_fst).exists_isLeast (hne.image Prod.fst)
  obtain ⟨b, hb⟩ := (hK.image continuous_fst).exists_isGreatest (hne.image Prod.fst)
  obtain ⟨c, hc⟩ := (hK.image continuous_snd).exists_isLeast (hne.image Prod.snd)
  obtain ⟨d, hd⟩ := (hK.image continuous_snd).exists_isGreatest (hne.image Prod.snd)
  have ha₀ : 0 < a := by
    obtain ⟨p, hp, rfl⟩ := ha.1
    exact hpos p hp
  have hrect (p : K) : p.val.1 ∈ Icc a b ∧ p.val.2 ∈ Icc c d :=
    ⟨⟨ha.2 (mem_image_of_mem Prod.fst p.property), hb.2 (mem_image_of_mem Prod.fst p.property)⟩,
    ⟨hc.2 (mem_image_of_mem Prod.snd p.property), hd.2 (mem_image_of_mem Prod.snd p.property)⟩⟩
  have hcd : c ≤ d := hd.2 hc.1
  -- Use the lower-left and upper-right corners of each grid strip.
  obtain ⟨t, ht, hgrid⟩ := melon_centering_compact_grid (b := b) ha₀ (half_pos hε)
  let corners := t.image (fun p => (p.1, c)) ∪ t.image (fun p => (p.2, d))
  have hcorners (q : corners) : q.val.1 ∈ Icc a b ∧ q.val.2 ∈ Icc c d := by
    rcases Finset.mem_union.mp q.property with hq | hq
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
      rw [← heq]
      exact ⟨(ht p hp).1, le_rfl, hcd⟩
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
      rw [← heq]
      exact ⟨(ht p hp).2, hcd, le_rfl⟩
  have hcpos (q : corners) : 0 < q.val.1 := ha₀.trans_le (hcorners q).1.1
  let E (j n : ℕ) : Set SheetBrownianEnvironment := {B | ∃ p : K,
    ε * Real.sqrt (j + 1) <
      |realJump(n, B, j, p.val.1, p.val.2, hpos p.val p.property) +
        Real.sqrt ((j + 1) / (2 * p.val.1))|}
  let C (q : corners) (j n : ℕ) : Set SheetBrownianEnvironment := {B |
    (ε / 2) * Real.sqrt (j + 1) <
      |realJump(n, B, j, q.val.1, q.val.2, hcpos q) + Real.sqrt ((j + 1) / (2 * q.val.1))|}
  -- Each fixed corner tail, and hence their finite union, is measurable.
  have hmeas (j n : ℕ) : MeasurableSet (⋃ q : corners, C q j n) := by
    apply MeasurableSet.iUnion
    intro q
    exact measurableSet_lt measurable_const
      (((measurable_realJump n j q.val.1 q.val.2 (hcpos q)).add_const _).abs)
  -- At each rank, every point and corner has a legal physical window for all large n.
  have hcover (j : ℕ) : ∀ᶠ n : ℕ in atTop, E j n ⊆ ⋃ q : corners, C q j n := by
    filter_upwards [eventually_gt_atTop j, airySheetPhysicalStart_eventually_le_window b c]
      with n hj hwindow
    rintro B ⟨p, hp⟩
    obtain ⟨v, hv, hleft, hright, hosc₁, hosc₂⟩ := hgrid p.val.1 (hrect p).1
    let q₁ : corners := ⟨(v.1, c), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩
    let q₂ : corners := ⟨(v.2, d), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩
    have hg := hwindow p.val.1 p.val.2 (hrect p).1.2 (hrect p).2.1
    have hg₁ := hwindow q₁.val.1 q₁.val.2 (hcorners q₁).1.2 (hcorners q₁).2.1
    have hg₂ := hwindow q₂.val.1 q₂.val.2 (hcorners q₂).1.2 (hcorners q₂).2.1
    have hj₁ := realJump_mono B hj (hcpos q₁) (hpos p.val p.property) hleft (hrect p).2.1 hg₁ hg
    have hj₂ := realJump_mono B hj (hpos p.val p.property) (hcpos q₂) hright (hrect p).2.2 hg hg₂
    -- Rescale the center differences by the same square root of the rank.
    have hscale : 0 < Real.sqrt ((j : ℝ) + 1) := by positivity
    have hdiff (x' : ℝ)
        (hosc : |1 / Real.sqrt (2 * p.val.1) - 1 / Real.sqrt (2 * x')| < ε / 2) :
        |Real.sqrt ((j + 1) / (2 * p.val.1)) - Real.sqrt ((j + 1) / (2 * x'))| <
          (ε / 2) * Real.sqrt (j + 1) := by
      rw [melon_centering_diff (by positivity), mul_comm (ε / 2)]
      exact mul_lt_mul_of_pos_left hosc hscale
    have hfar : 2 * ((ε / 2) * Real.sqrt (j + 1)) <
        |realJump(n, B, j, p.val.1, p.val.2, hpos p.val p.property) +
          Real.sqrt ((j + 1) / (2 * p.val.1))| := by
      rwa [← mul_assoc, show 2 * (ε / 2) = ε by ring]
    rcases melon_jump_deviation_at_corner _ _ _ _ _ _ _ hj₁ hj₂
        (hdiff q₁.val.1 hosc₁) (hdiff q₂.val.1 hosc₂) hfar with hq | hq
    · exact mem_iUnion.mpr ⟨q₁, hq⟩
    · exact mem_iUnion.mpr ⟨q₂, hq⟩
  -- Dominate the compact event's outer probability by the measurable corner union.
  have hbound (j : ℕ) :
      limsup (fun n => β.toMeasure (E j n)) atTop ≤
        ∑ q : corners, limsup (fun n => β.toMeasure (C q j n)) atTop := by
    refine (limsup_le_limsup (v := fun n => ∑ q : corners, β.toMeasure (C q j n)) ?_).trans
      (limsup_finset_sum_le Finset.univ _)
    filter_upwards [hcover j] with n hn
    calc
      β.toMeasure (E j n) ≤ β.toMeasure (⋃ q : corners, C q j n) := by
        rw [measure_eq_iInf' β.toMeasure (E j n)]
        exact iInf_le (fun s : {t // E j n ⊆ t ∧ MeasurableSet t} => β.toMeasure s.val)
          ⟨_, hn, hmeas j n⟩
      _ ≤ _ := measure_iUnion_fintype_le _ _
  -- Sum in the same rank variable and commute with the finite sum over corners.
  change (∑' j, limsup (fun n => β.toMeasure (E j n)) atTop) ≠ ∞
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.sum_ne_top.mpr
  intro q _
  exact h_brownian_melon_jump_pointwise_summable hB hind
    q.val.1 (hcpos q) q.val.2 (ε / 2) (half_pos hε)

end BrownianEnvironment

end PathLaws.DL
