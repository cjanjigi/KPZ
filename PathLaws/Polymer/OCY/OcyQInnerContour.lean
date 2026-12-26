module

public import PathLaws.Polymer.OCY.OcyQInnerContourAux
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-! The fixed-q inner contour deformation in Astra §2A's auxiliary argument for BCF `445`. -/

open MeasureTheory Set
open scoped Interval
open PathLaws.Polymer.OCY
open Complex (reProdIm)

namespace KPZErgodicity.GridTail

private theorem le_norm_qLaplaceContour (a r : ℝ) : a ≤ ‖(qLaplaceContour a r).1‖ := by
  -- The real displacement from the vertex is nonnegative on both outer rays.
  have hcos : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [qLaplaceContour, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg hcos (abs_nonneg _))

private theorem q_classical_vertical_radius (q : QParameter) (w : ℂ) (hw : 0 < ‖w‖) :
    Real.exp (Real.log q.1 * (2 - (Complex.log w / (Real.log q.1 : ℂ)).re)) * ‖w‖ =
      q.1 ^ 2 := by
  -- Taking the real part of the logarithmic coordinate subtracts the logarithm of the radius.
  have hlog : Real.log q.1 ≠ 0 := (Real.log_neg q.2.1 q.2.2).ne
  rw [Complex.div_ofReal_re, Complex.log_re,
    show Real.log q.1 * (2 - Real.log ‖w‖ / Real.log q.1) =
      2 * Real.log q.1 - Real.log ‖w‖ by field_simp [hlog],
    Real.exp_sub, Real.exp_log hw, div_mul_cancel₀ _ hw.ne', two_mul, Real.exp_add,
    Real.exp_log q.2.1, pow_two]

/-- The reflection formula gives holomorphy away from the Mellin poles on
the five segments of BCF `CaCsdef`. -/
private theorem bcf_mellinGamma_differentiableAt (s : ℂ)
    (hs : s.im ≠ 0 ∨ s.re = 1 / 2) :
    DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (-s) * Complex.Gamma (1 + s)) s := by
  have hsin : Complex.sin ((Real.pi : ℂ) * -s) ≠ 0 := by
    apply Complex.sin_ne_zero_iff.mpr
    intro n hn
    have hns : -s = (n : ℂ) := mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hn.trans (mul_comm _ _))
    rcases hs with hi | hre
    · apply hi
      have hh := congrArg Complex.im hns
      simpa only [Complex.neg_im, Complex.intCast_im, neg_eq_zero] using hh
    · have hh := congrArg Complex.re hns
      rw [Complex.neg_re, Complex.intCast_re, hre] at hh
      have habsurd : (2 * n : ℤ) = -1 := by
        exact_mod_cast (show (2 : ℝ) * (n : ℝ) = -1 by linarith only [hh])
      omega
  have he : (fun z : ℂ => Complex.Gamma (-z) * Complex.Gamma (1 + z)) =
      (fun z : ℂ => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * -z)) := by
    funext z
    rw [show (1 : ℂ) + z = 1 - -z by ring, Complex.Gamma_mul_Gamma_one_sub]
  rw [he]
  have hc : DifferentiableAt ℂ (fun _ : ℂ => (Real.pi : ℂ)) s := differentiableAt_const _
  exact hc.div (by fun_prop) hsin

/-- Astra §2A's auxiliary argument for BCF `445`. Replace an admissible inner contour by a pole-free detour of specified height. -/
theorem bcf_ocy_q_inner_contour_to_height
    (N : ℕ) (ε γ : PositiveTime) (ζ : Iio (0 : ℝ)) (R δ : ℝ → ℝ)
    (h : qLaplaceContourAdmissible (qWhittakerQ ε) (qWhittakerQ ε).1 R δ) (r r' : ℝ)
    (d : ℝ) (hd : 0 < d)
    (hfixed : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ d →
      Complex.exp ((Real.log (qWhittakerQ ε).1 : ℂ) * s) * (qLaplaceContour (qWhittakerQ ε).1 r).1 -
        (qLaplaceContour (qWhittakerQ ε).1 r').1 ≠ 0) :
    let q := qWhittakerQ ε
    let w := (qLaplaceContour q.1 r).1
    let R' := 2 - (Complex.log w / (Real.log q.1 : ℂ)).re
    let F := qFredholmIntegrand N q γ ζ q.1 (fun _ => R') (fun _ => d) r r'
    Integrable (qFredholmIntegrand N q γ ζ q.1 R δ r r') ∧ Integrable F ∧
      (∫ t, qFredholmIntegrand N q γ ζ q.1 R δ r r' t) = ∫ t, F t := by
  intro q w R' F
  let w' := (qLaplaceContour q.1 r').1
  let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
  let G := fun u : ℂ => Complex.exp ((γ.1 : ℂ) * (u - w)) *
    (qPochhammerInf q u / qPochhammerInf q w) ^ (N + 1)
  let f := fun s : ℂ => Complex.Gamma (-s) * Complex.Gamma (1 + s) *
    Complex.exp ((Real.log (-ζ.1) : ℂ) * s) * G (z s) / (z s - w')
  let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
  -- The exponential and the q-Pochhammer numerator give an entire factor in the image variable.
  have hG : Differentiable ℂ G := by
    apply Differentiable.mul (by fun_prop)
    exact ((differentiable_qPochhammerInf q).div_const _).pow _
  -- The outer contour opens to the right, so its vertex gives a lower bound on the radius.
  have hnorm : q.1 ≤ ‖w‖ := le_norm_qLaplaceContour q.1 r
  have hR' : 1 / 2 < R' := by
    have hlog : Real.log q.1 ≤ Real.log ‖w‖ := Real.log_le_log q.2.1 hnorm
    have hv : (Complex.log w / (Real.log q.1 : ℂ)).re ≤ 1 := by
      rw [Complex.div_ofReal_re, Complex.log_re, div_le_iff_of_neg (Real.log_neg q.2.1 q.2.2), one_mul]
      exact hlog
    dsimp only [R']
    linarith only [hv]
  -- Away from the Gamma and Cauchy poles the full contour integrand is holomorphic.
  have hdiff (s : ℂ) (hsep : z s - w' ≠ 0) (hs : s.im ≠ 0 ∨ s.re = 1 / 2) :
      DifferentiableAt ℂ f s := by
    have hz : DifferentiableAt ℂ z s := by dsimp only [z]; fun_prop
    have hGz := hG.differentiableAt.comp s hz
    exact (((bcf_mellinGamma_differentiableAt s hs).mul (by fun_prop)).mul hGz).div
      (hz.sub_const w') hsep
  -- The admissible contour gives separation on the original band; hfixed supplies the requested band.
  -- Together they cover the closed band up to max (δ r) d.
  have hsep (s : ℂ) (hx : 1 / 2 ≤ s.re) (hy : |s.im| ≤ max (δ r) d) : z s - w' ≠ 0 := by
    rcases le_total (δ r) d with hle | hle
    · rw [max_eq_right hle] at hy
      exact hfixed s hx hy
    · rw [max_eq_left hle] at hy
      exact bcf_ocy_q_detour_strip_ne_zero q q R δ h r r' s hx hy
  have hxy (x y : ℝ) :
      ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
    simp [Complex.mul_re, Complex.mul_im]
  -- Continuity on compact intervals gives integrability of the finite detour segments.
  have hH {S D : ℝ} (hS : 1 / 2 ≤ S) (hy : |D| ≤ max (δ r) d) (hD : D ≠ 0) :
      IntervalIntegrable (fun x => V x D) volume (1 / 2) S := by
    apply ContinuousOn.intervalIntegrable_of_Icc hS
    intro x hx
    let s := (x : ℂ) + (D : ℂ) * Complex.I
    have hx' : 1 / 2 ≤ s.re := (hxy x D).1.symm ▸ hx.1
    have hy' : |s.im| ≤ max (δ r) d := by rw [(hxy x D).2]; exact hy
    let g := fun x : ℝ => (x : ℂ) + (D : ℂ) * Complex.I
    have hg : ContinuousAt g x := by dsimp only [g]; fun_prop
    have hf : ContinuousAt f (g x) :=
      (hdiff s (hsep s hx' hy') (Or.inl ((hxy x D).2.symm ▸ hD))).continuousAt
    exact (hf.comp hg).continuousWithinAt
  have hM {D : ℝ} (hD : 0 < D) (hle : D ≤ max (δ r) d) :
      IntervalIntegrable (V (1 / 2)) volume (-D) D := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith only [hD])
    intro y hy
    let s := (↑(1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hsr : s.re = 1 / 2 := (hxy (1 / 2) y).1
    have hsi : |s.im| ≤ max (δ r) d := by rw [(hxy (1 / 2) y).2]; exact (abs_le.mpr hy).trans hle
    let g := fun y : ℝ => (↑(1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hg : ContinuousAt g y := by dsimp only [g]; fun_prop
    have hf : ContinuousAt f (g y) := (hdiff s (hsep s hsr.ge hsi) (Or.inr hsr)).continuousAt
    exact (hf.comp hg).continuousWithinAt
  -- At the new abscissa the image circle has radius q², strictly inside the outer vertex.
  have hB : Real.exp (Real.log q.1 * R') * ‖w‖ < q.1 := by
    change Real.exp (Real.log q.1 *
      (2 - (Complex.log w / (Real.log q.1 : ℂ)).re)) * ‖w‖ < q.1
    rw [q_classical_vertical_radius q w (q.2.1.trans_le hnorm), pow_two]
    exact mul_lt_of_lt_one_right q.2.1 q.2.2
  -- Admissibility gives the radius gap on the original ray. Both endpoint bounds
  -- therefore give the gap at the left edge of either oriented rectangle.
  have hA := bcf_ocy_q_vertical_radius_lt q q R δ h r
  have hrad : Real.exp (Real.log q.1 * min (R r) R') * ‖w‖ < ‖w'‖ := by
    apply lt_of_lt_of_le _ (le_norm_qLaplaceContour q.1 r')
    rcases le_total (R r) R' with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  -- Move the rays at the original height, absorbing the connectors into the detour.
  obtain ⟨hiOrig, _, heR'⟩ := bcf_ocy_q_shift_vertical_rays q w w' (R r) R' (δ r)
    (Real.log (-ζ.1)) (h r).1 hR' (h r).2.1 G hG hrad
    (hH (h r).1.le (by rw [abs_neg, abs_of_pos (h r).2.1]; exact le_max_left _ _)
      (neg_ne_zero.mpr (h r).2.1.ne')).symm
    (hM (h r).2.1 (le_max_left _ _))
    (hH (h r).1.le (by rw [abs_of_pos (h r).2.1]; exact le_max_left _ _) (h r).2.1.ne')
  -- Change the height on the shared abscissa. The radius gap supplies integrability
  -- at either height, and the intervening bands avoid both sets of poles.
  have hrays (D : ℝ) (hD : 0 < D) :
      IntegrableOn (V R') (Iic (-D)) ∧ IntegrableOn (V R') (Ioi D) := by
    obtain ⟨hupper, _, _, hlower, _, _⟩ :=
      bcf_ocy_q_vertical_ray_shift_of_radius q w w' R' R' D (Real.log (-ζ.1))
        le_rfl hD G hG (hB.trans_le (le_norm_qLaplaceContour q.1 r'))
    exact ⟨hlower R' (by simp), hupper R' (by simp)⟩
  have hpos : DifferentiableOn ℂ f (Icc (1 / 2) R' ×ℂ uIcc (δ r) d) := by
    intro s hs
    have hs' : s.re ∈ Icc (1 / 2) R' ∧ s.im ∈ uIcc (δ r) d := hs
    have hsi : 0 < s.im := (lt_min (h r).2.1 hd).trans_le hs'.2.1
    have hy : |s.im| ≤ max (δ r) d := by rw [abs_of_pos hsi]; exact hs'.2.2
    exact (hdiff s (hsep s hs'.1.1 hy) (Or.inl hsi.ne')).differentiableWithinAt
  have hneg : DifferentiableOn ℂ f (Icc (1 / 2) R' ×ℂ uIcc (-δ r) (-d)) := by
    intro s hs
    have hs' : s.re ∈ Icc (1 / 2) R' ∧ s.im ∈ uIcc (-δ r) (-d) := hs
    have hsi : s.im < 0 := hs'.2.2.trans_lt (max_lt_iff.mpr
      ⟨neg_neg_of_pos (h r).2.1, neg_neg_of_pos hd⟩)
    have hy : |s.im| ≤ max (δ r) d := by
      rw [abs_of_neg hsi]
      rcases min_le_iff.mp hs'.2.1 with h₁ | h₂
      · exact (neg_le.mp h₁).trans (le_max_left _ _)
      · exact (neg_le.mp h₂).trans (le_max_right _ _)
    exact (hdiff s (hsep s hs'.1.1 hy) (Or.inl hsi.ne)).differentiableWithinAt
  obtain ⟨hlOrig, huOrig⟩ := hrays (δ r) (h r).2.1
  obtain ⟨hlNew, huNew⟩ := hrays d hd
  obtain ⟨_, hiF, heF⟩ := bcf_mellinBarnes_shift_height f R' (δ r) d hR' (h r).2.1 hd hneg hpos
    hlOrig hlNew huOrig huNew
    (by simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      hM (h r).2.1 (le_max_left _ _))
    (by simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      hM hd (le_max_right _ _))
  -- Restore the outer tangent and the two normalizing constants.
  let c := (qLaplaceContour q.1 r).2 / (2 * Real.pi * Complex.I) ^ 2
  have hrepl (Ra Da : ℝ → ℝ) (t : ℝ) :
      qFredholmIntegrand N q γ ζ q.1 Ra Da r r' t =
        (f (mellinBarnesLine (Ra r) (Da r) t).1 * (mellinBarnesLine (Ra r) (Da r) t).2) * c := by
    simp only [qFredholmIntegrand, f, z, G, w, w', c]
    ring
  have hmatch : F = fun t =>
      (f (mellinBarnesLine R' d t).1 * (mellinBarnesLine R' d t).2) * c := funext (hrepl _ _)
  have hmatchOrig : qFredholmIntegrand N q γ ζ q.1 R δ r r' = fun t =>
      (f (mellinBarnesLine (R r) (δ r) t).1 * (mellinBarnesLine (R r) (δ r) t).2) * c :=
    funext (hrepl R δ)
  rw [hmatchOrig, hmatch]
  refine ⟨hiOrig.mul_const c, hiF.mul_const c, ?_⟩
  rw [integral_mul_const, integral_mul_const, heR', heF]

end KPZErgodicity.GridTail
