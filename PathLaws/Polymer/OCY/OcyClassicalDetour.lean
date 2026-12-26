module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_mellin_reflection (s : ℂ) :
    Complex.Gamma (-s) * Complex.Gamma (1 + s) = -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
  rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, div_neg, neg_div]

private theorem bcf_amplitude_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) :
    DifferentiableAt ℂ (fun w => (Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) s := by
  simp only [div_eq_mul_inv]
  have hInv := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const v)
  have hpart := ((differentiable_const (c := Complex.Gamma v)).mul hInv).pow (N + 1)
  have hden' : DifferentiableAt ℂ (fun w => (v + w - v')⁻¹) s := by fun_prop (disch := exact hden)
  exact ((hpart s).mul (by fun_prop)).mul hden'

private theorem bcf_unparametrized_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) (hsin : Complex.sin (Real.pi * s) ≠ 0) :
    DifferentiableAt ℂ (bcfUnparametrizedIntegrand N τ u v v') s := by
  have hrel (w : ℂ) : bcfUnparametrizedIntegrand N τ u v v' w =
      (-(Real.pi : ℂ) / Complex.sin (Real.pi * w)) *
       ((Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) := by
    rw [bcfUnparametrizedIntegrand, bcf_mellin_reflection]; ring
  rw [show bcfUnparametrizedIntegrand N τ u v v' = _ from funext hrel]
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => -(Real.pi : ℂ) / Complex.sin (Real.pi * w)) s := by
    fun_prop (disch := exact hsin)
  exact h₁.mul (bcf_amplitude_differentiableAt N τ u hden)

/-- BCF `CaCsdef` and `kvvprime`. A rectangle between two positive detour
heights contributes zero. The same identity applies between two negative
detour heights. Each of the four segment integrals is well-defined. -/
theorem bcf_detour_rectangle (N : ℕ) (τ u : PositiveTime) (v v' : ℂ) (L R a b : ℝ)
    (hLR : L ≤ R) (hab : a ≤ b) (hside : 0 < a ∨ b < 0)
    (hsep : ∀ s : ℂ, s.re ∈ Icc L R → s.im ∈ Icc a b → v + s - v' ≠ 0) :
    let f := bcfUnparametrizedIntegrand N τ u v v'
    IntervalIntegrable (fun x : ℝ => f (x + a * Complex.I)) volume L R ∧
    IntervalIntegrable (fun x : ℝ => f (x + b * Complex.I)) volume L R ∧
    IntervalIntegrable (fun y : ℝ => f (L + y * Complex.I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => f (R + y * Complex.I)) volume a b ∧
    ((∫ x in L..R, f (x + a * Complex.I)) - (∫ x in L..R, f (x + b * Complex.I)) +
      Complex.I * (∫ y in a..b, f (R + y * Complex.I)) -
      Complex.I * (∫ y in a..b, f (L + y * Complex.I))) = 0 := by
  intro f
  let U := {s : ℂ | s.re ∈ Icc L R ∧ s.im ∈ Icc a b}
  -- The rectangle avoids the real sine poles and the Cauchy denominator vanishes nowhere.
  have hd : DifferentiableOn ℂ f U := by
    intro s hs
    have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
      have hi := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.intCast_im, mul_zero] at hi
      have his : s.im = 0 := (mul_eq_zero.mp hi).resolve_left Real.pi_ne_zero
      change s.re ∈ Icc L R ∧ s.im ∈ Icc a b at hs
      rcases hside with ha | hb
      · exact (ne_of_gt (ha.trans_le hs.2.1)) his
      · exact (ne_of_lt (hs.2.2.trans_lt hb)) his
    exact (bcf_unparametrized_differentiableAt N τ u (hsep s hs.1 hs.2) hsin).differentiableWithinAt
  -- Continuity on compact sides gives interval integrability.
  have hiH (y : ℝ) (hy : y ∈ Icc a b) :
      IntervalIntegrable (fun x : ℝ => f (x + y * Complex.I)) volume L R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hLR]
    exact hd.continuousOn.comp (by fun_prop) (fun x hx => by
      simpa only [U, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] using
        (show x ∈ Icc L R ∧ y ∈ Icc a b from ⟨hx, hy⟩))
  have hiV (x : ℝ) (hx : x ∈ Icc L R) :
      IntervalIntegrable (fun y : ℝ => f (x + y * Complex.I)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hd.continuousOn.comp (by fun_prop) (fun y hy => by
      simpa only [U, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] using
        (show x ∈ Icc L R ∧ y ∈ Icc a b from ⟨hx, hy⟩))
  refine ⟨hiH a ⟨le_rfl, hab⟩, hiH b ⟨hab, le_rfl⟩,
    hiV L ⟨le_rfl, hLR⟩, hiV R ⟨hLR, le_rfl⟩, ?_⟩
  -- Cauchy’s rectangle theorem supplies the oriented boundary identity.
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨L, a⟩ ⟨R, b⟩ (by
    change DifferentiableOn ℂ f (Complex.reProdIm (uIcc L R) (uIcc a b))
    apply hd.mono
    intro s hs
    simpa only [U, mem_ofPred_eq, Complex.mem_reProdIm, uIcc_of_le hLR, uIcc_of_le hab] using hs)

/-- BCF `CaCsdef`. On a fixed finite cutoff the inner detour may change
height as long as the Cauchy denominator stays clear of the detour. -/
theorem bcf_truncated_detour_height_independent (N : ℕ) (τ u : PositiveTime)
    (v v' : ℂ) (R T a b : ℝ) (hR : 1 / 2 ≤ R) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (hsep : ∀ s : ℂ, (s.re = R ∧ s.im ∈ Icc (-T) T) ∨
      (s.re ∈ Icc (1 / 2) R ∧ s.im ∈ Icc (-b) b) → v + s - v' ≠ 0) :
    let f := bcfUnparametrizedIntegrand N τ u v v'
    let F (x y : ℝ) := f ((x : ℂ) + (y : ℂ) * Complex.I)
    ∃ (_h : ∀ q ∈ Icc a b,
        IntervalIntegrable (fun y => F R y) volume (-T) (-q) ∧
        IntervalIntegrable (fun x => F x (-q)) volume (1 / 2) R ∧
        IntervalIntegrable (fun y => F (1 / 2) y) volume (-q) q ∧
        IntervalIntegrable (fun x => F x q) volume (1 / 2) R ∧
        IntervalIntegrable (fun y => F R y) volume q T),
      let detour (q : Icc a b) :=
        Complex.I * (∫ y in (-T)..(-(q : ℝ)), F R y) -
          (∫ x in (1 / 2 : ℝ)..R, F x (-(q : ℝ))) +
          Complex.I * (∫ y in (-(q : ℝ))..(q : ℝ), F (1 / 2) y) +
          (∫ x in (1 / 2 : ℝ)..R, F x (q : ℝ)) +
          Complex.I * (∫ y in (q : ℝ)..T, F R y)
      detour ⟨a, le_rfl, hab⟩ = detour ⟨b, hab, le_rfl⟩ := by
  intro f F
  have hcoords (x y : ℝ) : (((x : ℂ) + (y : ℂ) * Complex.I).re = x) ∧
      (((x : ℂ) + (y : ℂ) * Complex.I).im = y) := by simp
  -- Sine poles are absent off the real axis and on the half-integer line.
  have hsin (x y : ℝ) (hs : y ≠ 0 ∨ x = 1 / 2) :
      Complex.sin (Real.pi * ((x : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
    intro hh
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hh
    rcases hs with h | h
    · have hi := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.intCast_im, mul_zero, (hcoords x y).2] at hi
      exact h ((mul_eq_zero.mp hi).resolve_left Real.pi_ne_zero)
    · have hr := congrArg Complex.re hk
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.intCast_re, mul_zero] at hr
      rw [(hcoords x y).1, h, mul_comm (k : ℝ)] at hr
      have hr' : (1 / 2 : ℝ) = k := mul_left_cancel₀ Real.pi_ne_zero hr
      have hk' : (2 : ℝ) * k = 1 := by linarith only [hr']
      have : (2 : ℤ) * k = 1 := by exact_mod_cast hk'
      omega
  have hQ (q : ℝ) (hq : q ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (1 / 2) R) (y : ℝ)
      (hy : y = -q ∨ y = q) : ContinuousAt f ((x : ℂ) + (y : ℂ) * Complex.I) := by
    have hq₀ := ha.trans_le hq.1
    have him : y ∈ Icc (-b) b := by rcases hy with rfl | rfl <;> constructor <;> linarith [hq.2]
    have hne : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    exact (bcf_unparametrized_differentiableAt N τ u (hsep _ (Or.inr (by
      simpa only [(hcoords x y).1, (hcoords x y).2] using And.intro hx him)))
      (hsin x y (Or.inl hne))).continuousAt
  have hH (q : ℝ) (hq : q ∈ Icc a b) (y : ℝ) (hy : y = -q ∨ y = q) :
      IntervalIntegrable (fun x => F x y) volume (1 / 2) R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    intro x hx
    exact ((hQ q hq x hx y hy).comp (f := fun x : ℝ => x + y * Complex.I)
      (by fun_prop)).continuousWithinAt
  have hv (x l r : ℝ) (hlr : l ≤ r)
      (hs' : ∀ y ∈ Icc l r, (y ≠ 0 ∨ x = 1 / 2) ∧
        v + ((x : ℂ) + (y : ℂ) * Complex.I) - v' ≠ 0) :
      IntervalIntegrable (fun y => F x y) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr]
    intro y hy
    obtain ⟨hi, hd⟩ := hs' y hy
    exact ((bcf_unparametrized_differentiableAt N τ u hd (hsin x y hi)).continuousAt.comp
      (f := fun y : ℝ => x + y * Complex.I) (by fun_prop)).continuousWithinAt
  -- Establish integrability on the full vertical segments, then restrict to subintervals.
  have hL : IntervalIntegrable (fun y => F (1 / 2) y) volume (-b) b :=
    hv (1 / 2) (-b) b (by linarith) fun y hy => ⟨Or.inr rfl,
      hsep _ (Or.inr (by simpa only [(hcoords (1 / 2) y).1, (hcoords (1 / 2) y).2] using
        (show (1 / 2 : ℝ) ∈ Icc (1 / 2) R ∧ y ∈ Icc (-b) b from ⟨⟨le_rfl, hR⟩, hy⟩)))⟩
  have hRn : IntervalIntegrable (fun y => F R y) volume (-T) (-a) := by
    refine hv R (-T) (-a) (by linarith) fun y hy => ⟨Or.inl (ne_of_lt (by linarith [hy.2])), ?_⟩
    apply hsep _ (Or.inl _)
    rw [(hcoords R y).1, (hcoords R y).2]
    exact ⟨rfl, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hRp : IntervalIntegrable (fun y => F R y) volume a T := by
    refine hv R a T (hab.trans hbT) fun y hy => ⟨Or.inl (ne_of_gt (ha.trans_le hy.1)), ?_⟩
    apply hsep _ (Or.inl _)
    rw [(hcoords R y).1, (hcoords R y).2]
    exact ⟨rfl, ⟨by linarith [hy.1], hy.2⟩⟩
  have hL' (l r : ℝ) (hlr : l ≤ r) (hl : -b ≤ l) (hr : r ≤ b) :
      IntervalIntegrable (fun y => F (1 / 2) y) volume l r := hL.mono_set (by
    rw [uIcc_of_le hlr, uIcc_of_le (by linarith : -b ≤ b)]
    exact Icc_subset_Icc hl hr)
  have hRn' (l r : ℝ) (hlr : l ≤ r) (hl : -T ≤ l) (hr : r ≤ -a) :
      IntervalIntegrable (fun y => F R y) volume l r := hRn.mono_set (by
    rw [uIcc_of_le hlr, uIcc_of_le (by linarith : -T ≤ -a)]
    exact Icc_subset_Icc hl hr)
  have hRp' (l r : ℝ) (hlr : l ≤ r) (hl : a ≤ l) (hr : r ≤ T) :
      IntervalIntegrable (fun y => F R y) volume l r := hRp.mono_set (by
    rw [uIcc_of_le hlr, uIcc_of_le (hab.trans hbT)]
    exact Icc_subset_Icc hl hr)
  refine ⟨fun q hq => ⟨hRn' _ _ (by linarith [hq.2]) le_rfl (by linarith [hq.1]),
    hH q hq (-q) (Or.inl rfl), hL' _ _ (by linarith [hq.1]) (by linarith [hq.2]) hq.2,
    hH q hq q (Or.inr rfl), hRp' _ _ (hq.2.trans hbT) hq.1 le_rfl⟩, ?_⟩
  -- Apply Cauchy to the lower and upper rectangles and cancel adjacent sides.
  have hLow := (bcf_detour_rectangle N τ u v v' (1 / 2) R (-b) (-a) hR (by linarith)
    (Or.inr (by linarith)) fun s hx hy => hsep s (Or.inr ⟨hx, ⟨hy.1, by linarith [hy.2]⟩⟩)).2.2.2.2
  have hHigh := (bcf_detour_rectangle N τ u v v' (1 / 2) R a b hR hab (Or.inl ha)
    fun s hx hy => hsep s (Or.inr ⟨hx, ⟨by linarith [hy.1], hy.2⟩⟩)).2.2.2.2
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hRn' (-T) (-b) (by linarith) le_rfl (by linarith))
    (hRn' (-b) (-a) (by linarith) (by linarith) le_rfl)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hRp' a b hab le_rfl hbT)
    (hRp' b T hbT hab le_rfl)
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hL' (-b) (-a) (by linarith) le_rfl (by linarith))
    (hL' (-a) a (by linarith) (by linarith) hab)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hL' (-b) a (by linarith) le_rfl hab) (hL' a b hab (by linarith) le_rfl)
  dsimp only
  rw [← h₁, ← h₂, ← h₄, ← h₃]
  linear_combination hLow + hHigh

/-- BCF `CaCsdef` and `eq5.11`. Moving the right side of a truncated
inner detour to the right changes its integral by the upper connector
minus the lower connector. -/
theorem bcf_truncated_detour_right_shift (N : ℕ) (τ u : PositiveTime)
    (v v' : ℂ) (L R δ T : ℝ) (hL : 1 / 2 ≤ L) (hLR : L ≤ R)
    (hδ : 0 < δ) (hT : δ ≤ T) (hline : 0 < v.re + L - v'.re)
    (hstrip : ∀ s : ℂ, s.re ∈ Icc (1 / 2) R → s.im ∈ Icc (-δ) δ → v + s - v' ≠ 0) :
    let F (x y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u v v' ((x : ℂ) + (y : ℂ) * Complex.I)
    let D (r : ℝ) :=
      Complex.I * (∫ y in (-T)..(-δ), F r y) - (∫ x in (1 / 2 : ℝ)..r, F x (-δ)) +
        Complex.I * (∫ y in (-δ)..δ, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..r, F x δ) +
        Complex.I * (∫ y in δ..T, F r y)
    (∀ r ∈ Icc L R,
      IntervalIntegrable (fun y => F r y) volume (-T) (-δ) ∧
      IntervalIntegrable (fun x => F x (-δ)) volume (1 / 2) r ∧
      IntervalIntegrable (fun y => F (1 / 2) y) volume (-δ) δ ∧
      IntervalIntegrable (fun x => F x δ) volume (1 / 2) r ∧
      IntervalIntegrable (fun y => F r y) volume δ T) ∧
    IntervalIntegrable (fun x => F x T) volume L R ∧
    IntervalIntegrable (fun x => F x (-T)) volume L R ∧
    D R - D L = (∫ x in L..R, F x T) - (∫ x in L..R, F x (-T)) := by
  intro F D
  -- The real-part gap excludes the Cauchy pole throughout the right-hand strip.
  have hsep (s : ℂ) (hx : L ≤ s.re) : v + s - v' ≠ 0 := by
    have h : (0 : ℝ) < (v + s - v').re := by
      simp only [Complex.sub_re, Complex.add_re]
      linarith only [hline, hx]
    exact norm_pos_iff.mp (h.trans_le (Complex.re_le_norm _))
  have hi (r : ℝ) (hr : r ∈ Icc L R) :=
    (bcf_truncated_detour_height_independent N τ u v v' r T δ δ (hL.trans hr.1) hδ le_rfl hT
      (fun s hs => by
        rcases hs with ⟨hs, -⟩ | ⟨hx, hy⟩
        · exact hsep s (hs ▸ hr.1)
        · exact hstrip s ⟨hx.1, hx.2.trans hr.2⟩ hy)).choose δ ⟨le_rfl, le_rfl⟩
  obtain ⟨hBottom, hNeg, -, -, hLo⟩ :=
    bcf_detour_rectangle N τ u v v' L R (-T) (-δ) hLR (neg_le_neg hT)
      (Or.inr (neg_neg_of_pos hδ)) (fun s hx _ => hsep s hx.1)
  obtain ⟨hPos, hTop, -, -, hUp⟩ :=
    bcf_detour_rectangle N τ u v v' L R δ T hLR hT
      (Or.inl hδ) (fun s hx _ => hsep s hx.1)
  -- The central segment cancels, and additivity removes the shared horizontal pieces.
  refine ⟨hi, hTop, hBottom, ?_⟩
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi L ⟨le_rfl, hLR⟩).2.1 hNeg
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi L ⟨le_rfl, hLR⟩).2.2.2.1 hPos
  dsimp only [D]
  rw [← h₁, ← h₂]
  linear_combination hLo + hUp


end KPZErgodicity.GridTail
