module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace PathLaws.Analysis

private lemma intervalIntegrable_inv_sub {u v : ℝ} {l : ℝ → ℂ} (hl : Continuous l)
    {p : ℂ} (hp : ∀ t ∈ uIcc u v, l t ≠ p) :
    IntervalIntegrable (fun t => (l t - p)⁻¹) volume u v :=
  ((hl.continuousOn.sub continuousOn_const).inv₀ fun t ht =>
    sub_ne_zero.mpr (hp t ht)).intervalIntegrable

private lemma integral_log_sub {u v : ℝ} {l : ℝ → ℂ} {w p : ℂ}
    (hl : ∀ t, HasDerivAt l w t)
    (hs : ∀ t ∈ uIcc u v, l t - p ∈ slitPlane) :
    w * (∫ t in u..v, (l t - p)⁻¹) = log (l v - p) - log (l u - p) := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hl t).continuousAt
  have hi := intervalIntegrable_inv_sub hc (fun t ht => sub_ne_zero.mp
    (slitPlane_ne_zero (hs t ht)))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      simpa only [smul_eq_mul] using (hasDerivAt_log (hs t ht)).scomp t ((hl t).sub_const p))
    (hi.const_mul w)

private lemma hasDerivAt_real_add_mul (v k : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => v + (x : ℂ) * k) k t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa only [ofReal_one, id_eq] using! (hasDerivAt_id t).ofReal_comp
  simpa using (h.mul_const k).const_add v

private lemma rectangle_inv_sub {a b c d : ℝ} {p : ℂ}
    (hp : p ∈ Ioo a b ×ℂ Ioo c d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + c * I - p)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + d * I - p)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + y * I - p)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + y * I - p)⁻¹) =
      2 * Real.pi * I := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := mem_reProdIm.mp hp
  -- The principal logarithm is a primitive on the bottom, right and top.
  have hh (h : ℝ) (hne : h ≠ p.im) :
      (∫ x : ℝ in a..b, ((x : ℂ) + h * I - p)⁻¹) =
        log ((b : ℂ) + h * I - p) - log ((a : ℂ) + h * I - p) := by
    have hder (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) + h * I) 1 x := by
      simpa [add_comm] using hasDerivAt_real_add_mul (h * I) 1 x
    simpa only [one_mul] using integral_log_sub (p := p) hder (u := a) (v := b)
      (fun t _ => mem_slitPlane_iff.mpr (Or.inr (by simpa using sub_ne_zero.mpr hne)))
  have hr := integral_log_sub (p := p) (hasDerivAt_real_add_mul b I) (u := c) (v := d)
    (fun t _ => mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hb)))
  -- On the left, the primitive uses the logarithm of the negated argument.
  have hl := integral_log_sub (p := -p) (hasDerivAt_real_add_mul (-(a : ℂ)) (-I))
    (u := c) (v := d)
    (fun t _ => mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr ha)))
  have he (y : ℝ) : (-(a : ℂ) + (y : ℂ) * -I - -p) =
      -((a : ℂ) + y * I - p) := by ring
  simp only [he, inv_neg, intervalIntegral.integral_neg, neg_mul_neg] at hl
  -- The logarithms differ by opposite half turns at the two left corners.
  have hbot : log (-((a : ℂ) + c * I - p)) =
      log ((a : ℂ) + c * I - p) + Real.pi * I := by
    rw [Complex.log, arg_neg_eq_arg_add_pi_of_im_neg (by simpa using sub_neg.mpr hc),
      norm_neg, Complex.log, ofReal_add, add_mul]
    ring
  have htop : log (-((a : ℂ) + d * I - p)) =
      log ((a : ℂ) + d * I - p) - Real.pi * I := by
    rw [Complex.log, arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using sub_pos.mpr hd),
      norm_neg, Complex.log, ofReal_sub, sub_mul]
    ring
  have hbottom := hh c hc.ne
  have htopEdge := hh d hd.ne'
  rw [hbottom, htopEdge, hr, hl, hbot, htop]
  ring

/-- The rectangle residue theorem for finitely many simple poles, using
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` after subtracting
the principal parts. The bottom and right edges are traversed in the increasing
direction and the top and left edges in the decreasing direction. Each
`res p` is the value at `p` of a holomorphic local numerator.

This supplies the finite rectangle step omitted in the contour prescription
of BCF `eq5.11`. Once the horizontal edges vanish in the strip limit, solving
for the left upward contour integral gives the right upward contour integral
minus 2πi times the residue sum. That correction is the sum of the clockwise
circle integrals. -/
theorem integral_boundary_rect_eq_sum_residues {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (P : Finset ℂ) {f res : ℂ → ℂ}
    (hp : ∀ p ∈ P, p ∈ Ioo a b ×ℂ Ioo c d)
    (hf : DifferentiableOn ℂ f ((Icc a b ×ℂ Icc c d) \ (P : Set ℂ)))
    (hres : ∀ p ∈ P, ∃ g : ℂ → ℂ, g p = res p ∧
      (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p)) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b ∧
      IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d ∧
      IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d ∧
      (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
        I * (∫ y : ℝ in c..d, f (b + y * I)) -
        I * (∫ y : ℝ in c..d, f (a + y * I)) =
        2 * Real.pi * I * ∑ p ∈ P, res p := by
  classical
  choose g hg hdg hfg using hres
  let principal (p z : ℂ) := res p / (z - p)
  let F (z : ℂ) :=
    if hz : z ∈ P then deriv (g z hz) z - ∑ p ∈ P.erase z, principal p z
    else f z - ∑ p ∈ P, principal p z
  have hprincipal {p z : ℂ} (hn : z ≠ p) : DifferentiableAt ℂ (principal p) z :=
    DifferentiableAt.div (differentiableAt_const _) (differentiableAt_id.sub_const p) (sub_ne_zero.mpr hn)
  -- At each pole the local difference quotient fills in the missing value.
  have hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc c d) := by
    intro z hz
    by_cases hpz : z ∈ P
    · have hg' : DifferentiableAt ℂ (dslope (g z hpz) z) z := by
        obtain ⟨s, hsub, ho, hs⟩ := mem_nhds_iff.mp (hdg z hpz)
        exact ((Complex.differentiableOn_dslope (ho.mem_nhds hs)).mpr
          (fun w hw => (hsub hw).differentiableWithinAt)).differentiableAt (ho.mem_nhds hs)
      have hsum : DifferentiableAt ℂ (fun w => ∑ p ∈ P.erase z, principal p w) z :=
        DifferentiableAt.fun_sum fun p hp' => hprincipal (Finset.ne_of_mem_erase hp').symm
      apply ((hg'.sub hsum).congr_of_eventuallyEq ?_).differentiableWithinAt
      have havoid : ∀ᶠ w in 𝓝 z, w ∉ P.erase z :=
        (P.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hpunct := eventually_nhdsWithin_iff.mp (hfg z hpz)
      filter_upwards [havoid, hpunct] with w hw heq
      by_cases hwz : w = z
      · subst w
        simp [F, hpz, dslope_same]
      · have hwP : w ∉ P := fun hw' => hw (Finset.mem_erase.mpr ⟨hwz, hw'⟩)
        have hs := Finset.sum_erase_add P (fun p => principal p w) hpz
        simp only [Pi.sub_apply, F, dite_eq_right hwP, dslope_of_ne _ hwz, slope_def_field, hg z hpz,
          heq hwz, ← hs, principal]
        rw [sub_div]
        ring
    · have havoid : ((P : Set ℂ)ᶜ) ∈ 𝓝 z :=
        P.finite_toSet.isClosed.isOpen_compl.mem_nhds hpz
      have hz' : z ∈ (Icc a b ×ℂ Icc c d) \ (P : Set ℂ) := ⟨hz, hpz⟩
      have hdiff := hf z hz'
      rw [show (Icc a b ×ℂ Icc c d) \ (P : Set ℂ) =
        (Icc a b ×ℂ Icc c d) ∩ (P : Set ℂ)ᶜ from rfl,
        differentiableWithinAt_inter havoid] at hdiff
      have hsum : DifferentiableAt ℂ (fun w => ∑ p ∈ P, principal p w) z :=
        DifferentiableAt.fun_sum fun p hp' =>
        hprincipal (fun he => hpz (he.symm ▸ hp'))
      refine (hdiff.sub hsum.differentiableWithinAt).congr_of_eventuallyEq
        ((eventually_nhdsWithin_of_eventually_nhds havoid).mono fun w hw => by simp [F, show w ∉ P from hw])
        (by simp [F, hpz])
  -- On each edge the original function is the regular part plus the finite sum.
  have hedge {u v : ℝ} {l : ℝ → ℂ} (hl : Continuous l)
      (hm : ∀ t ∈ uIcc u v, l t ∈ (Icc a b ×ℂ Icc c d) \ (P : Set ℂ)) :
      IntervalIntegrable (fun t => f (l t)) volume u v ∧
        (∫ t in u..v, f (l t)) =
          (∫ t in u..v, F (l t)) + ∑ p ∈ P, res p * (∫ t in u..v, (l t - p)⁻¹) := by
    have hFint : IntervalIntegrable (fun t => F (l t)) volume u v := (hF.continuousOn.comp hl.continuousOn
      (fun t ht => (hm t ht).1)).intervalIntegrable (μ := volume)
    have hi (p : ℂ) (hp' : p ∈ P) :
        IntervalIntegrable (fun t => principal p (l t)) volume u v := by
      simpa only [principal, div_eq_mul_inv] using
        (intervalIntegrable_inv_sub hl (fun t ht he => (hm t ht).2 (he.symm ▸ hp'))).const_mul
          (res p)
    refine ⟨(hf.continuousOn.comp hl.continuousOn hm).intervalIntegrable, ?_⟩
    calc
      _ = ∫ t in u..v, F (l t) + ∑ p ∈ P, principal p (l t) :=
        intervalIntegral.integral_congr (fun t ht => by
          simp [F, show l t ∉ P from (hm t ht).2])
      _ = _ := by
        have hs : IntervalIntegrable (fun t => ∑ p ∈ P, principal p (l t)) volume u v := by
          convert IntervalIntegrable.sum P hi using 1
          ext t
          simp only [Finset.sum_apply]
        rw [intervalIntegral.integral_add hFint hs,
          intervalIntegral.integral_finsetSum hi]
        simp only [principal, div_eq_mul_inv, intervalIntegral.integral_const_mul]
  have hh (h : ℝ) (hc' : h = c ∨ h = d) := hedge (u := a) (v := b)
    (l := fun x : ℝ => (x : ℂ) + h * I) (by fun_prop) (fun t ht => by
      rw [uIcc_of_le hab.le] at ht
      refine ⟨mem_reProdIm.mpr ⟨by simpa using ht, ?_⟩, ?_⟩
      · rcases hc' with rfl | rfl <;> simp [hcd.le]
      · intro hm
        have hi := (mem_reProdIm.mp (hp _ hm)).2
        rcases hc' with rfl | rfl <;> simp at hi)
  have hv (h : ℝ) (ha' : h = a ∨ h = b) := hedge (u := c) (v := d)
    (l := fun y : ℝ => (h : ℂ) + y * I) (by fun_prop) (fun t ht => by
      rw [uIcc_of_le hcd.le] at ht
      refine ⟨mem_reProdIm.mpr ⟨?_, by simpa using ht⟩, ?_⟩
      · rcases ha' with rfl | rfl <;> simp [hab.le]
      · intro hm
        have hi := (mem_reProdIm.mp (hp _ hm)).1
        rcases ha' with rfl | rfl <;> simp at hi)
  obtain ⟨hic, ec⟩ := hh c (Or.inl rfl)
  obtain ⟨hid, ed⟩ := hh d (Or.inr rfl)
  obtain ⟨hib, eb⟩ := hv b (Or.inr rfl)
  obtain ⟨hia, ea⟩ := hv a (Or.inl rfl)
  refine ⟨hic, hid, hib, hia, ?_⟩
  -- Cauchy–Goursat cancels the regular part, leaving the periods of the poles.
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨a, c⟩ ⟨b, d⟩ (by simpa only [uIcc_of_le hab.le, uIcc_of_le hcd.le] using hF)
  simp only [smul_eq_mul] at hzero
  rw [ec, ed, eb, ea]
  calc
    _ = ∑ p ∈ P, res p *
        ((∫ x : ℝ in a..b, ((x : ℂ) + c * I - p)⁻¹) -
          (∫ x : ℝ in a..b, ((x : ℂ) + d * I - p)⁻¹) +
          I * (∫ y : ℝ in c..d, ((b : ℂ) + y * I - p)⁻¹) -
          I * (∫ y : ℝ in c..d, ((a : ℂ) + y * I - p)⁻¹)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_left_comm _ I]
      linear_combination hzero
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp' => by rw [rectangle_inv_sub (hp p hp'), mul_comm]

end PathLaws.Analysis
