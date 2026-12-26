module

public import PathLaws.Whittaker.Defs

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

noncomputable section


namespace OpenMathHelpers

/-- The indicator, regarded as a real number, that the cut at `t` lies below `x`. -/
private def high (x t : ℝ) : ℝ := if t < x then 1 else 0

/-- The indicator that a cut separates `x` and `y`. -/
private def sep (x y t : ℝ) : ℝ :=
  high x t * (1 - high y t) + (1 - high x t) * high y t

/-- The number of separated unordered pairs, on a single cut. -/
private def spectralCut {n : ℕ} (f : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), sep (f j) (f k) t

/-- The number of separated cross pairs, on a single cut. -/
private def crossCut {n m : ℕ} (f : Fin n → ℝ) (g : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, sep (f i) (g j) t

/-- The nonnegative defect of a cut. Let `r` count lower-row coordinates `b i ≤ t`
and `s` count upper-row coordinates `a j ≤ t`. Then `B = n - r` and
`A = n + 1 - s`, so `A - B = 1 + r - s` and the defect is Astra's
`(r - s)(r - s + 1)`. The `Ico` convention includes the lower endpoint and
excludes the upper endpoint; at a coordinate equal to the cut, `high` counts
it on the left. -/
private def defect {n : ℕ} (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  let B : ℝ := ((Finset.univ.filter fun i => t < b i).card : ℝ)
  let A : ℝ := ((Finset.univ.filter fun j => t < a j).card : ℝ)
  (A - B) * (A - B - 1)

-- A pair contributes exactly on the interval between its coordinates.

private lemma sep_eq_indicator (x y t : ℝ) :
    sep x y t =
      Set.indicator (Set.Ico (min x y) (max x y)) (fun _ => (1 : ℝ)) t := by
  classical
  by_cases h : x ≤ y
  · by_cases htx : t < x
    · have hty : t < y := htx.trans_le h
      simp [sep, high, Set.mem_Ico,
        min_eq_left h, max_eq_right h, htx, hty]
    · have hxt : x ≤ t := le_of_not_gt htx
      by_cases hty : t < y
      · simp [sep, high, Set.mem_Ico,
          min_eq_left h, max_eq_right h, htx, hty, hxt]
      · have hyt : y ≤ t := le_of_not_gt hty
        simp [sep, high, Set.mem_Ico,
          min_eq_left h, max_eq_right h, htx, hty, hxt]
  · have h' : y ≤ x := le_of_not_ge h
    by_cases hty : t < y
    · have htx : t < x := hty.trans_le h'
      simp [sep, high, Set.mem_Ico,
        min_eq_right h', max_eq_left h', htx, hty]
    · have hyt : y ≤ t := le_of_not_gt hty
      by_cases htx : t < x
      · simp [sep, high, Set.mem_Ico,
          min_eq_right h', max_eq_left h', htx, hty, hyt]
      · have hxt : x ≤ t := le_of_not_gt htx
        simp [sep, high, Set.mem_Ico,
          min_eq_right h', max_eq_left h', htx, hty, hyt]

private lemma abs_eq_integral_sep (x y : ℝ) :
    |x - y| = ∫ t, sep x y t := by
  classical
  simp only [sep_eq_indicator]
  rw [MeasureTheory.integral_indicator measurableSet_Ico]
  by_cases h : x ≤ y
  · simp [min_eq_left h, max_eq_right h,

      abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
  · have h' : y ≤ x := le_of_not_ge h
    simp [min_eq_right h', max_eq_left h',

      abs_of_nonneg (sub_nonneg.mpr h'),
      max_eq_left (sub_nonneg.mpr h')]

private lemma integrable_sep (x y : ℝ) : MeasureTheory.Integrable (sep x y) := by
  classical
  have h : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Set.Ico (min x y) (max x y)) := by
    apply MeasureTheory.integrableOn_const
    all_goals simp
  have hi := h.integrable_indicator measurableSet_Ico
  have heq : sep x y =
      Set.indicator (Set.Ico (min x y) (max x y)) (fun _ => (1 : ℝ)) := by
    funext t
    exact sep_eq_indicator x y t
  rw [heq]
  exact hi

private lemma integrable_spectralCut {n : ℕ} (f : Fin n → ℝ) :
    MeasureTheory.Integrable (spectralCut f) := by
  classical
  unfold spectralCut
  refine MeasureTheory.integrable_finsetSum _ ?_
  intro j hj
  refine MeasureTheory.integrable_finsetSum _ ?_
  intro k hk
  exact integrable_sep (f j) (f k)

private lemma integrable_crossCut {n m : ℕ} (f : Fin n → ℝ) (g : Fin m → ℝ) :
    MeasureTheory.Integrable (crossCut f g) := by
  classical
  unfold crossCut
  refine MeasureTheory.integrable_finsetSum _ ?_
  intro i hi
  refine MeasureTheory.integrable_finsetSum _ ?_
  intro j hj
  exact integrable_sep (f i) (g j)

private lemma integral_spectralCut {n : ℕ} (f : Fin n → ℝ) :
    (∫ t, spectralCut f t) = spectralDistance f := by
  classical
  calc
    (∫ t, spectralCut f t) =
        ∑ j, ∫ t, ∑ k ∈ Finset.univ.filter (j < ·), sep (f j) (f k) t := by
      unfold spectralCut
      refine MeasureTheory.integral_finsetSum _ ?_
      intro j hj
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro k hk
      exact integrable_sep (f j) (f k)
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), ∫ t, sep (f j) (f k) t := by
      apply Finset.sum_congr rfl
      intro j hj
      refine MeasureTheory.integral_finsetSum _ ?_
      intro k hk
      exact integrable_sep (f j) (f k)
    _ = ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |f j - f k| := by
      simp only [← abs_eq_integral_sep]
    _ = spectralDistance f := rfl

private lemma integral_crossCut {n m : ℕ} (f : Fin n → ℝ) (g : Fin m → ℝ) :
    (∫ t, crossCut f g t) = ∑ i, ∑ j, |f i - g j| := by
  classical
  calc
    (∫ t, crossCut f g t) = ∑ i, ∫ t, ∑ j, sep (f i) (g j) t := by
      unfold crossCut
      refine MeasureTheory.integral_finsetSum _ ?_
      intro i hi
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro j hj
      exact integrable_sep (f i) (g j)
    _ = ∑ i, ∑ j, ∫ t, sep (f i) (g j) t := by
      apply Finset.sum_congr rfl
      intro i hi
      refine MeasureTheory.integral_finsetSum _ ?_
      intro j hj
      exact integrable_sep (f i) (g j)
    _ = ∑ i, ∑ j, |f i - g j| := by
      simp only [← abs_eq_integral_sep]

-- Count unordered separated pairs using the symmetric ordered sum.

private lemma pairSum_two {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  classical
  let S : ℝ := ∑ i, ∑ j, if i < j then f i j else 0
  let T : ℝ := ∑ i, ∑ j, if j < i then f i j else 0
  have hpoint (i j : Fin n) :
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have hn : ¬j < i := not_lt_of_ge hij.le
      simp [hij, hn]
    · subst j
      simp [hdiag]
    · have hn : ¬i < j := not_lt_of_ge hij.le
      simp [hij, hn]
  have hfull : (∑ i, ∑ j, f i j) = S + T := by
    calc
      (∑ i, ∑ j, f i j) =
          ∑ i, ∑ j, ((if i < j then f i j else 0) +
            (if j < i then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hpoint i j
      _ = S + T := by
        simp only [S, T, Finset.sum_add_distrib]
  have hT : T = S := by
    calc
      T = ∑ j, ∑ i, if j < i then f i j else 0 := by
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, if i < j then f j i else 0 := rfl
      _ = S := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i < j
        · simp [hij, hsymm j i]
        · simp [hij]
  have hS : S = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp only [S, Finset.sum_filter]
  rw [hfull, hT, hS]
  ring

private lemma sum_high {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    (∑ i, high (f i) t) =
      ((Finset.univ.filter fun i => t < f i).card : ℝ) := by
  classical
  simp [high]

private lemma sum_one_sub_high {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    (∑ i, (1 - high (f i) t)) =
      (n : ℝ) - ((Finset.univ.filter fun i => t < f i).card : ℝ) := by
  classical
  rw [Finset.sum_sub_distrib]
  simp [sum_high]

private lemma crossCut_count {n m : ℕ} (f : Fin n → ℝ) (g : Fin m → ℝ) (t : ℝ) :
    crossCut f g t =
      ((Finset.univ.filter fun i => t < f i).card : ℝ) *
          ((m : ℝ) - ((Finset.univ.filter fun j => t < g j).card : ℝ)) +
        ((n : ℝ) - ((Finset.univ.filter fun i => t < f i).card : ℝ)) *
          ((Finset.univ.filter fun j => t < g j).card : ℝ) := by
  classical
  have hf := sum_high f t
  have hg := sum_high g t
  have hfl := sum_one_sub_high f t
  have hgl := sum_one_sub_high g t
  unfold crossCut sep
  simp only [Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  rw [hf, hg, hfl, hgl]

private lemma spectralCut_count {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    spectralCut f t =
      ((Finset.univ.filter fun i => t < f i).card : ℝ) *
        ((n : ℝ) - ((Finset.univ.filter fun i => t < f i).card : ℝ)) := by
  classical
  have htwo := pairSum_two (fun i j => sep (f i) (f j) t)
    (fun i j => by
      unfold sep
      ring)
    (fun i => by
      by_cases h : t < f i <;> simp [sep, high, h])
  have hcross := crossCut_count f f t
  change (∑ i, ∑ j, sep (f i) (f j) t) = 2 * spectralCut f t at htwo
  change (∑ i, ∑ j, sep (f i) (f j) t) =
    ((Finset.univ.filter fun i => t < f i).card : ℝ) *
        ((n : ℝ) - ((Finset.univ.filter fun i => t < f i).card : ℝ)) +
      ((n : ℝ) - ((Finset.univ.filter fun i => t < f i).card : ℝ)) *
        ((Finset.univ.filter fun i => t < f i).card : ℝ) at hcross
  nlinarith

-- Astra (5): the cross-row count minus within-row counts is the cut defect.

private lemma rawCut_eq_defect {n : ℕ} (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) (t : ℝ) :
    crossCut b a t - spectralCut b t - spectralCut a t = defect b a t := by
  classical
  rw [crossCut_count, spectralCut_count, spectralCut_count]
  simp only [defect, Nat.cast_add, Nat.cast_one]
  ring

private lemma integral_defect_formula {n : ℕ} (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    (∑ i, ∑ j, |b i - a j|) - spectralDistance b - spectralDistance a =
      ∫ t, defect b a t := by
  classical
  have hc := integrable_crossCut b a
  have hb := integrable_spectralCut b
  have ha := integrable_spectralCut a
  calc
    (∑ i, ∑ j, |b i - a j|) - spectralDistance b - spectralDistance a =
        (∫ t, crossCut b a t) - (∫ t, spectralCut b t) -
          (∫ t, spectralCut a t) := by
      rw [integral_crossCut, integral_spectralCut, integral_spectralCut]
    _ = ∫ t, (crossCut b a t - spectralCut b t - spectralCut a t) := by
      have h₁ :
          (∫ t, crossCut b a t - spectralCut b t) =
            (∫ t, crossCut b a t) - ∫ t, spectralCut b t :=
        MeasureTheory.integral_sub hc hb
      have h₂ :
          (∫ t, (crossCut b a t - spectralCut b t) - spectralCut a t) =
            (∫ t, crossCut b a t - spectralCut b t) -
              ∫ t, spectralCut a t :=
        MeasureTheory.integral_sub (hc.sub hb) ha
      rw [← h₁, ← h₂]
    _ = ∫ t, defect b a t := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => rawCut_eq_defect b a t)

private lemma integrable_defect {n : ℕ} (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    MeasureTheory.Integrable (defect b a) := by
  classical
  have heq : defect b a =
      fun t => crossCut b a t - spectralCut b t - spectralCut a t := by
    funext t
    exact (rawCut_eq_defect b a t).symm
  rw [heq]
  exact ((integrable_crossCut b a).sub (integrable_spectralCut b)).sub
    (integrable_spectralCut a)

-- The difference of the two cut counts is an integer, so its defect is nonnegative.

private lemma defect_nonneg {n : ℕ} (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) (t : ℝ) :
    0 ≤ defect b a t := by
  classical
  let B : ℕ := (Finset.univ.filter fun i => t < b i).card
  let A : ℕ := (Finset.univ.filter fun j => t < a j).card
  change 0 ≤ ((A : ℝ) - (B : ℝ)) * (((A : ℝ) - (B : ℝ)) - 1)
  by_cases h : A ≤ B
  · have hr : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
    have h₁ : (A : ℝ) - (B : ℝ) ≤ 0 := by linarith
    have h₂ : ((A : ℝ) - (B : ℝ)) - 1 ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
  · have h' : B + 1 ≤ A := Nat.lt_of_not_ge h
    have hr : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast h'
    have h₁ : 0 ≤ (A : ℝ) - (B : ℝ) := by linarith
    have h₂ : 0 ≤ ((A : ℝ) - (B : ℝ)) - 1 := by linarith
    exact mul_nonneg h₁ h₂

private lemma two_le_defect_of_card {B A : ℕ} (h : B + 2 ≤ A) :
    2 ≤ ((A : ℝ) - (B : ℝ)) * (((A : ℝ) - (B : ℝ)) - 1) := by
  have hr : (B : ℝ) + 2 ≤ (A : ℝ) := by exact_mod_cast h
  have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hp : 0 ≤ (((A : ℝ) - (B : ℝ)) - 2) *
      (((A : ℝ) - (B : ℝ)) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma two_mul_interval_le_integral {n : ℕ}
    (b : Fin n → ℝ) (a : Fin (n + 1) → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hbound : ∀ t ∈ Set.Ico u v, 2 ≤ defect b a t)
    (hDint : MeasureTheory.Integrable (defect b a)) :
    2 * (v - u) ≤ ∫ t, defect b a t := by
  classical
  have hlower : MeasureTheory.Integrable (fun t => (2 : ℝ) * sep u v t) :=
    (integrable_sep u v).const_mul 2
  have hpoint : (fun t => (2 : ℝ) * sep u v t) ≤ defect b a := by
    intro t
    change 2 * sep u v t ≤ defect b a t
    by_cases ht : t ∈ Set.Ico u v
    · have hs : sep u v t = 1 := by
        rw [sep_eq_indicator, min_eq_left huv, max_eq_right huv]
        simp [ht]
      rw [hs, mul_one]
      exact hbound t ht
    · have hs : sep u v t = 0 := by
        rw [sep_eq_indicator, min_eq_left huv, max_eq_right huv]
        simp [ht]
      rw [hs, mul_zero]
      exact defect_nonneg b a t
  have hm := MeasureTheory.integral_mono hlower hDint hpoint
  have heval : (∫ t, (2 : ℝ) * sep u v t) = 2 * (v - u) := by
    rw [MeasureTheory.integral_const_mul, ← abs_eq_integral_sep,
      abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  calc
    2 * (v - u) = ∫ t, (2 : ℝ) * sep u v t := heval.symm
    _ ≤ ∫ t, defect b a t := hm

end OpenMathHelpers

/-- The adjacent-row spectral estimate of Astra §5, equation (5) and the following
excess bound. Astra uses this estimate in §6 to repair the Fubini argument at
Kozlowski lines 5993–6028. -/
theorem spectral_distance_cut
    (N : ℕ) (b : TodaState N) (a : TodaState (N + 1)) :
    let q := (∑ i, ∑ j, |b i - a j|) - spectralDistance b - spectralDistance a
    0 ≤ q ∧ ∀ i,
      2 * max 0 (max (b i - Finset.univ.sup' Finset.univ_nonempty a)
        (Finset.univ.inf' Finset.univ_nonempty a - b i)) ≤ q := by
  classical
  dsimp only
  let q : ℝ := (∑ i, ∑ j, |b i - a j|) - spectralDistance b - spectralDistance a
  change 0 ≤ q ∧ ∀ i,
    2 * max 0 (max (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i)) ≤ q
  have hq_def : q = ∫ t, OpenMathHelpers.defect b a t := by
    exact OpenMathHelpers.integral_defect_formula b a
  have hDint : MeasureTheory.Integrable (OpenMathHelpers.defect b a) :=
    OpenMathHelpers.integrable_defect b a
  have hq0 : 0 ≤ q := by
    rw [hq_def]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall
        (fun t => OpenMathHelpers.defect_nonneg b a t))
  refine ⟨hq0, ?_⟩
  intro i
  -- Above the upper range, the cut defect is at least two on the excess interval.
  have hu : 2 * (b i - Finset.univ.sup' Finset.univ_nonempty a) ≤ q := by
    by_cases h : 0 < b i - Finset.univ.sup' Finset.univ_nonempty a
    · have huv : Finset.univ.sup' Finset.univ_nonempty a ≤ b i := by linarith
      have hI : 2 * (b i - Finset.univ.sup' Finset.univ_nonempty a) ≤
          ∫ t, OpenMathHelpers.defect b a t := by
        apply OpenMathHelpers.two_mul_interval_le_integral b a
          (Finset.univ.sup' Finset.univ_nonempty a) (b i) huv _ hDint
        intro t ht
        have hAempty : (Finset.univ.filter fun j => t < a j) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro j hj
          have hle : a j ≤ Finset.univ.sup' Finset.univ_nonempty a :=
            Finset.le_sup' a (Finset.mem_univ j)
          exact not_lt_of_ge (hle.trans ht.1)
        have hA : (Finset.univ.filter fun j => t < a j).card = 0 := by
          rw [hAempty]
          rfl
        have hB : 1 ≤ (Finset.univ.filter fun j => t < b j).card := by
          apply Finset.card_pos.mpr
          exact ⟨i, by simp [ht.2]⟩
        have hBr : (1 : ℝ) ≤
            ((Finset.univ.filter fun j => t < b j).card : ℝ) := by
          exact_mod_cast hB
        unfold OpenMathHelpers.defect
        rw [hA]
        simp only [Nat.cast_zero]
        let Br : ℝ := ((Finset.univ.filter fun j => t < b j).card : ℝ)
        change 2 ≤ (0 - Br) * (0 - Br - 1)
        have hp : 0 ≤ (Br - 1) * (Br + 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      rwa [← hq_def] at hI
    · have hz : b i - Finset.univ.sup' Finset.univ_nonempty a ≤ 0 :=
        le_of_not_gt h
      nlinarith
  -- Below the upper range, the missing lower coordinate gives the same bound.
  have hl : 2 * (Finset.univ.inf' Finset.univ_nonempty a - b i) ≤ q := by
    by_cases h : 0 < Finset.univ.inf' Finset.univ_nonempty a - b i
    · have huv : b i ≤ Finset.univ.inf' Finset.univ_nonempty a := by linarith
      have hI : 2 * (Finset.univ.inf' Finset.univ_nonempty a - b i) ≤
          ∫ t, OpenMathHelpers.defect b a t := by
        apply OpenMathHelpers.two_mul_interval_le_integral b a
          (b i) (Finset.univ.inf' Finset.univ_nonempty a) huv _ hDint
        intro t ht
        have hAfilter : (Finset.univ.filter fun j => t < a j) = Finset.univ := by
          apply Finset.filter_true_of_mem
          intro j hj
          exact lt_of_lt_of_le ht.2 (Finset.inf'_le a (Finset.mem_univ j))
        have hA : (Finset.univ.filter fun j => t < a j).card = (N + 1) + 1 := by
          rw [hAfilter]
          simp
        have hi_not : i ∉ (Finset.univ.filter fun j => t < b j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_lt_of_ge ht.1
        have hc := Finset.card_le_card
          (Finset.subset_univ
            (insert i (Finset.univ.filter fun j => t < b j)))
        rw [Finset.card_insert_of_notMem hi_not] at hc
        have hB : (Finset.univ.filter fun j => t < b j).card + 1 ≤ N + 1 := by
          simpa using hc
        have hnat : (Finset.univ.filter fun j => t < b j).card + 2 ≤
            (N + 1) + 1 := by
          omega
        unfold OpenMathHelpers.defect
        rw [hA]
        exact OpenMathHelpers.two_le_defect_of_card hnat
      rwa [← hq_def] at hI
    · have hz : Finset.univ.inf' Finset.univ_nonempty a - b i ≤ 0 :=
        le_of_not_gt h
      nlinarith
  have hm : 2 * max (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i) ≤ q := by
    rcases le_total (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  rcases le_total (0 : ℝ)
    (max (b i - Finset.univ.sup' Finset.univ_nonempty a)
      (Finset.univ.inf' Finset.univ_nonempty a - b i)) with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]
    nlinarith

end
end PathLaws.Whittaker
