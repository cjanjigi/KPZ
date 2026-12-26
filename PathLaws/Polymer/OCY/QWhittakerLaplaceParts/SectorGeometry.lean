module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
public import PathLaws.Measure.ComplexFredholmSeriesAux
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section

section
open Complex Filter MeasureTheory Metric Set
open scoped Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private abbrev φ : ℝ := Real.pi / 8

private theorem tan_φ_pos : 0 < Real.tan φ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity [Real.pi_pos]) (by unfold φ; linarith [Real.pi_pos])

private def circleWidth (R x : ℝ) : ℝ := Real.sqrt (x * (R - x))

private def sectorWidth (R x : ℝ) : ℝ :=
  min (x * Real.tan φ) (Real.sqrt (R ^ 2 - x ^ 2))

private def interpolatedWidth (R σ x : ℝ) : ℝ :=
  (1 - σ) * circleWidth R x + σ * sectorWidth R x

private theorem circleWidth_shift (q : QParameter) {R δ x : ℝ}
    (hδ : 0 < δ) (hRδ : δ < (1 - q.1) * R) (hx : x ∈ Icc 0 R) :
    q.1 * circleWidth R x < circleWidth R (q.1 * x + δ) := by
  have h₁ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h₂ : 0 < q.1 * x + δ := add_pos_of_nonneg_of_pos (mul_nonneg q.2.1.le hx.1) hδ
  have hy : 0 < R - (q.1 * x + δ) := by
    have := mul_le_mul_of_nonneg_left hx.2 q.2.1.le
    linarith only [this, hRδ]
  have h₃ := mul_nonneg h₂.le hy.le
  have ha : q.1 * (R - x) < R - (q.1 * x + δ) := by linarith only [hRδ]
  have hp : q.1 ^ 2 * (x * (R - x)) < (q.1 * x + δ) * (R - (q.1 * x + δ)) := by
    calc
      _ = (q.1 * x) * (q.1 * (R - x)) := by ring
      _ ≤ (q.1 * x) * (R - (q.1 * x + δ)) := mul_le_mul_of_nonneg_left ha.le
        (mul_nonneg q.2.1.le hx.1)
      _ < _ := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hδ) hy
  unfold circleWidth
  apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₃]
  exact hp

private theorem sectorWidth_shift (q : QParameter) {R δ x : ℝ}
    (hδ : 0 < δ) (hRδ : δ < (1 - q.1) * R) (hx : x ∈ Icc 0 R) :
    q.1 * sectorWidth R x < sectorWidth R (q.1 * x + δ) := by
  have hR0 := hx.1.trans hx.2
  have hy0 : 0 ≤ q.1 * x + δ := add_nonneg (mul_nonneg q.2.1.le hx.1) hδ.le
  have hqRx := mul_le_mul_of_nonneg_left hx.2 q.2.1.le
  have hyR : q.1 * x + δ < R := by linarith only [hRδ, hqRx]
  have hqRδ : q.1 * R + δ < R := by linarith only [hRδ]
  have h₁ : 0 ≤ R ^ 2 - x ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hx.2 2)
  have h₂ : 0 ≤ R ^ 2 - (q.1 * x + δ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hy0 hyR.le 2)
  have ha : q.1 * (x * Real.tan φ) < (q.1 * x + δ) * Real.tan φ := by
    have h := mul_lt_mul_of_pos_right (lt_add_of_pos_right (q.1 * x) hδ) tan_φ_pos
    simpa only [mul_assoc] using h
  have hsq : q.1 ^ 2 * (R ^ 2 - x ^ 2) < R ^ 2 - (q.1 * x + δ) ^ 2 := by
    have hh := pow_lt_pow_left₀ hqRδ (add_nonneg (mul_nonneg q.2.1.le hR0) hδ.le) (by decide : 2 ≠ 0)
    nlinarith only [hh, mul_le_mul_of_nonneg_right hqRx (show 0 ≤ 2 * δ by positivity)]
  have hb : q.1 * Real.sqrt (R ^ 2 - x ^ 2) < Real.sqrt (R ^ 2 - (q.1 * x + δ) ^ 2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
    exact hsq
  apply lt_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) q.2.1.le).trans_lt ha
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) q.2.1.le).trans_lt hb

/-- The bounded contours in BCF `vertLines` can keep the (q)-nesting
through interpolation of the horizontal sections of disks and sectors. -/
private theorem vertLines_interpolated_nesting (q : QParameter) (a b R σ : ℝ)
    (hs : σ ∈ Icc (0 : ℝ) 1) (hδ : a < q.1 * b)
    (hRδ : q.1 * b - a < (1 - q.1) * R)
    (z : ℂ) (hx : z.re - b ∈ Icc 0 R) (hy : |z.im| ≤ interpolatedWidth R σ (z.re - b)) :
    let w := (q.1 : ℂ) * z
    w.re - a ∈ Ioo 0 R ∧ |w.im| < interpolatedWidth R σ (w.re - a) := by
  intro w
  let x := z.re - b
  let δ := q.1 * b - a
  have hδ0 : 0 < δ := sub_pos.mpr hδ
  have he : w.re - a = q.1 * x + δ := by
    rw [Complex.re_ofReal_mul]
    dsimp only [x, δ]
    ring
  rw [he]
  refine ⟨⟨add_pos_of_nonneg_of_pos (mul_nonneg q.2.1.le hx.1) hδ0, ?_⟩, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hx.2 q.2.1.le
    change q.1 * x ≤ q.1 * R at h
    linarith only [h, hRδ]
  · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos q.2.1]
    refine (mul_le_mul_of_nonneg_left hy q.2.1.le).trans_lt ?_
    have hC := circleWidth_shift q hδ0 hRδ hx
    have hS := sectorWidth_shift q hδ0 hRδ hx
    dsimp only [interpolatedWidth]
    by_cases hp : 0 < σ
    · have ha := mul_le_mul_of_nonneg_left hC.le (sub_nonneg.mpr hs.2)
      have hb := mul_lt_mul_of_pos_left hS hp
      nlinarith only [add_lt_add_of_le_of_lt ha hb]
    · have hz : σ = 0 := le_antisymm (le_of_not_gt hp) hs.1
      simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using hC

private abbrev UnitSegment := Icc (0 : ℝ) 1

private def horizontalRadius (R t : ℝ) : ℝ :=
  R * (1 - Real.cos (2 * Real.pi * t)) / 2

private theorem horizontalRadius_mem (R : ℝ) (hR : 0 ≤ R) (t : ℝ) :
    horizontalRadius R t ∈ Icc 0 R := by
  unfold horizontalRadius
  have hcos := Real.abs_cos_le_one (2 * Real.pi * t)
  have h := abs_le.mp hcos
  constructor <;> nlinarith only [mul_nonneg hR (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left h.1 hR]

private def interpolatedContour (a R σ t : ℝ) : ℂ :=
  let x := horizontalRadius R t
  let y := interpolatedWidth R σ x
  ⟨a + x, if t ≤ 1 / 2 then -y else y⟩

private theorem interpolatedWidth_nonneg {R σ x : ℝ} (hs : σ ∈ UnitSegment)
    (hx : x ∈ Icc 0 R) : 0 ≤ interpolatedWidth R σ x := by
  apply add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (Real.sqrt_nonneg _))
  exact mul_nonneg hs.1 (le_min (mul_nonneg hx.1 tan_φ_pos.le) (Real.sqrt_nonneg _))

private theorem interpolatedWidth_pos {R σ x : ℝ} (hs : σ ∈ UnitSegment)
    (hx : x ∈ Ioo 0 R) : 0 < interpolatedWidth R σ x := by
  have hC : 0 < circleWidth R x := Real.sqrt_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hS : 0 < sectorWidth R x := lt_min (mul_pos hx.1 tan_φ_pos)
    (Real.sqrt_pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num))))
  by_cases hp : 0 < σ
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hC.le) (mul_pos hp hS)
  · have h0 : σ = 0 := le_antisymm (le_of_not_gt hp) hs.1
    simpa only [interpolatedWidth, h0, sub_zero, one_mul, zero_mul, add_zero] using hC

private theorem interpolatedContour_boundary (a R σ t : ℝ) (hR : 0 ≤ R) (hs : σ ∈ UnitSegment) :
    let z := interpolatedContour a R σ t
    z.re - a ∈ Icc 0 R ∧ |z.im| = interpolatedWidth R σ (z.re - a) := by
  intro z
  have hx := horizontalRadius_mem R hR t
  have he : z.re - a = horizontalRadius R t := add_sub_cancel_left _ _
  rw [he]
  refine ⟨hx, ?_⟩
  change |if t ≤ 1 / 2 then -_ else _| = _
  split <;> simp only [abs_neg, abs_of_nonneg (interpolatedWidth_nonneg hs hx)]

private theorem interpolatedContour_continuous (a R : ℝ) (hR : 0 ≤ R) :
    Continuous (Function.uncurry (interpolatedContour a R)) := by
  have hx : Continuous (horizontalRadius R) := by unfold horizontalRadius; fun_prop
  have hw : Continuous (fun p : ℝ × ℝ => interpolatedWidth R p.1 (horizontalRadius R p.2)) := by
    unfold interpolatedWidth circleWidth sectorWidth
    fun_prop
  change Continuous (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm
    (a + horizontalRadius R p.2,
      if p.2 ≤ 1 / 2 then -interpolatedWidth R p.1 (horizontalRadius R p.2)
      else interpolatedWidth R p.1 (horizontalRadius R p.2)))
  apply Complex.equivRealProdCLM.symm.continuous.comp
  apply Continuous.prodMk
  · exact continuous_const.add (hx.comp continuous_snd)
  · apply Continuous.if_le hw.neg hw continuous_snd continuous_const
    intro p hp
    have hh : horizontalRadius R p.2 = R := by
      unfold horizontalRadius
      rw [hp, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      ring
    rw [hh]
    have hz : interpolatedWidth R p.1 R = 0 := by
      simp only [interpolatedWidth, circleWidth, sectorWidth, sub_self, mul_zero, Real.sqrt_zero,
        min_eq_right (mul_nonneg hR tan_φ_pos.le), add_zero]
    simp only [Pi.neg_apply, hh, hz, neg_zero]

private theorem interpolatedContour_closed (a R σ : ℝ) :
    interpolatedContour a R σ 0 = interpolatedContour a R σ 1 := by
  have h0 : horizontalRadius R 0 = 0 := by simp [horizontalRadius]
  have h1 : horizontalRadius R 1 = 0 := by simp [horizontalRadius, Real.cos_two_pi]
  have hw : interpolatedWidth R σ 0 = 0 := by
    simp [interpolatedWidth, circleWidth, sectorWidth]
  apply Complex.ext <;> simp only [interpolatedContour, h0, h1, hw, neg_zero, ite_self]

/-- Along the bounded homotopy for BCF `vertLines`, the original pole,
zero, and every shifted later contour point stay off the boundary. -/
private theorem vertLines_interpolated_poles (q : QParameter) (a b : Ioo (0 : ℝ) 1)
    (R σ t t' : ℝ) (hR : 2 / (1 - q.1) ≤ R) (hs : σ ∈ UnitSegment)
    (hab : a.1 < q.1 * b.1) :
    let z := interpolatedContour a.1 R σ t
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (q.1 : ℂ) * interpolatedContour b.1 R σ t' := by
  intro z
  have hR' := (div_le_iff₀ (sub_pos.mpr q.2.2)).mp hR
  have hR0 := (div_pos two_pos (sub_pos.mpr q.2.2)).le.trans hR
  have hR2 : 2 ≤ R := hR'.trans (mul_le_of_le_one_right hR0 (by linarith [q.2.1]))
  have hz := interpolatedContour_boundary a.1 R σ t hR0 hs
  have hw := interpolatedContour_boundary b.1 R σ t' hR0 hs
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h := hz.1.1
    change 0 ≤ z.re - a.1 at h
    rw [he, Complex.zero_re] at h
    linarith [a.2.1]
  · intro he
    have h : |z.im| = interpolatedWidth R σ (z.re - a.1) := hz.2
    rw [he, Complex.one_im, abs_zero, Complex.one_re] at h
    exact (interpolatedWidth_pos hs ⟨sub_pos.mpr a.2.2, by linarith [a.2.1]⟩).ne' h.symm
  · have hδ := (mul_lt_of_lt_one_left b.2.1 q.2.2)
    have hn := vertLines_interpolated_nesting q a.1 b.1 R σ hs hab
      (by linarith [a.2.1, b.2.2]) _ hw.1 hw.2.le
    intro he
    have h : |z.im| = interpolatedWidth R σ (z.re - a.1) := hz.2
    rw [he] at h
    exact hn.2.ne h

private def signedWidth (t y : ℝ) : ℝ := if t ≤ 1 / 2 then -y else y

private theorem horizontalRadius_eq (R t : ℝ) :
    horizontalRadius R t = R * Real.sin (Real.pi * t) ^ 2 := by
  unfold horizontalRadius
  rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
  nlinarith only [congrArg (R * ·) (Real.sin_sq_add_cos_sq (Real.pi * t))]

private theorem signedWidth_circle (R : ℝ) (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ UnitSegment) :
    signedWidth t (circleWidth R (horizontalRadius R t)) =
      -(R / 2 * Real.sin (2 * Real.pi * t)) := by
  have hsq : horizontalRadius R t * (R - horizontalRadius R t) =
      (R / 2 * Real.sin (2 * Real.pi * t)) ^ 2 := by
    unfold horizontalRadius
    nlinarith only [congrArg ((R ^ 2 / 4) * ·) (Real.sin_sq_add_cos_sq (2 * Real.pi * t))]
  rw [circleWidth, hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hR two_pos.le)]
  by_cases h : t ≤ 1 / 2
  · have hh : 0 ≤ Real.sin (2 * Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [ht.1])
        (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
    simp only [signedWidth, h, ite_true, abs_of_nonneg hh]
  · have hangle : 0 ≤ 2 * Real.pi * t - Real.pi := by
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le]
    have hangle' : 2 * Real.pi * t - Real.pi ≤ Real.pi := by
      nlinarith only [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi hangle hangle'
    rw [Real.sin_sub_pi] at hh
    simp only [signedWidth, h, ite_false, abs_of_nonpos (neg_nonneg.mp hh), mul_neg]

private theorem signedWidth_arc (R : ℝ) (hR : 0 ≤ R) {t : ℝ} (ht : t ∈ UnitSegment) :
    signedWidth t (Real.sqrt (R ^ 2 - horizontalRadius R t ^ 2)) =
      -(Real.sqrt R * Real.cos (Real.pi * t) * Real.sqrt (R + horizontalRadius R t)) := by
  have hx := horizontalRadius_mem R hR t
  have hleft : R - horizontalRadius R t = R * Real.cos (Real.pi * t) ^ 2 := by
    rw [horizontalRadius_eq]
    nlinarith only [congrArg (R * ·) (Real.sin_sq_add_cos_sq (Real.pi * t))]
  rw [show R ^ 2 - horizontalRadius R t ^ 2 =
    (R - horizontalRadius R t) * (R + horizontalRadius R t) by ring, hleft,
    Real.sqrt_mul (by positivity : 0 ≤ R * Real.cos (Real.pi * t) ^ 2),
    Real.sqrt_mul hR, Real.sqrt_sq_eq_abs]
  by_cases h : t ≤ 1 / 2
  · have hc : 0 ≤ Real.cos (Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg Real.pi_pos.le ht.1, Real.pi_pos],
        by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]⟩
    simp only [signedWidth, h, ite_true, abs_of_nonneg hc]
  · have hc : Real.cos (Real.pi * t) ≤ 0 := by
      have ha := mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le
      have hb := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
      simpa only [Real.cos_pi_div_two] using
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2)
          (by linarith only [hb]) (by linarith only [ha])
    simp only [signedWidth, h, ite_false, abs_of_nonpos hc, mul_neg, neg_mul]

private theorem cos_φ_pos : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by unfold φ; linarith [Real.pi_pos],
    by unfold φ; linarith [Real.pi_pos]⟩

private theorem sectorWidth_switch {R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc 0 R) :
    (x ≤ R * Real.cos φ → sectorWidth R x = x * Real.tan φ) ∧
      (R * Real.cos φ ≤ x → sectorWidth R x = Real.sqrt (R ^ 2 - x ^ 2)) := by
  let b := R * Real.cos φ
  have hb : 0 ≤ b := mul_nonneg hR.le cos_φ_pos.le
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by unfold φ; positivity) (by unfold φ; linarith [Real.pi_pos])
  have he : b * Real.tan φ = Real.sqrt (R ^ 2 - b ^ 2) := by
    have h : R ^ 2 - b ^ 2 = (R * Real.sin φ) ^ 2 := by
      dsimp only [b]
      nlinarith only [congrArg (R ^ 2 * ·) (Real.sin_sq_add_cos_sq φ)]
    rw [h, Real.sqrt_sq (mul_nonneg hR.le hs), Real.tan_eq_sin_div_cos]
    dsimp only [b]
    rw [mul_assoc, ← mul_div_assoc, mul_comm (Real.cos φ) (Real.sin φ), mul_div_cancel_right₀ _ cos_φ_pos.ne']
  constructor
  · intro h
    apply min_eq_left
    exact ((mul_le_mul_of_nonneg_right h tan_φ_pos.le).trans_eq he).trans
      (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1 h 2) _))
  · intro h
    apply min_eq_right
    exact ((Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hb h 2) _)).trans_eq he.symm).trans
      (mul_le_mul_of_nonneg_right h tan_φ_pos.le)

private theorem horizontalRadius_antipodal (R t : ℝ) :
    horizontalRadius R (1 - t) = horizontalRadius R t := by
  unfold horizontalRadius
  rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring, Real.cos_two_pi_sub]

private theorem horizontalRadius_strictMono (R : ℝ) (hR : 0 < R) :
    StrictMonoOn (horizontalRadius R) (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 2 * Real.pi * t ∈ Icc 0 Real.pi :=
    ⟨by positivity [ht.1], by nlinarith only [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le]⟩
  have ha := Real.strictAntiOn_cos (h x hx) (h y hy)
    (mul_lt_mul_of_pos_left hxy (by positivity [Real.pi_pos]))
  unfold horizontalRadius
  nlinarith only [mul_lt_mul_of_pos_left ha hR]

private theorem exists_sector_switch (R : ℝ) (hR : 0 < R) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), horizontalRadius R s = R * Real.cos φ := by
  have hc : Real.cos φ < 1 := by
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show φ ∈ Icc 0 Real.pi from ⟨by unfold φ; positivity, by unfold φ; linarith [Real.pi_pos]⟩)
      (show 0 < φ by unfold φ; positivity)
    simpa only [Real.cos_zero] using h
  have hx₀ : horizontalRadius R 0 = 0 := by simp [horizontalRadius]
  have hx₁ : horizontalRadius R (1 / 2) = R := by
    unfold horizontalRadius
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    ring
  have hcont : Continuous (horizontalRadius R) := by unfold horizontalRadius; fun_prop
  have hb : R * Real.cos φ ∈ Icc (horizontalRadius R 0) (horizontalRadius R (1 / 2)) := by
    rw [hx₀, hx₁]
    exact ⟨(mul_pos hR cos_φ_pos).le, (mul_lt_of_lt_one_right hR hc).le⟩
  obtain ⟨s, hs, he⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) hcont.continuousOn hb
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, he⟩
  · intro hh
    rw [← hh, hx₀] at he
    exact (mul_pos hR cos_φ_pos).ne' he.symm
  · intro hh
    rw [hh, hx₁] at he
    exact (mul_lt_of_lt_one_right hR hc).ne he.symm

private theorem interpolatedContour_eq (a R σ t : ℝ) :
    interpolatedContour a R σ t = Complex.equivRealProdCLM.symm
      (a + horizontalRadius R t,
        (1 - σ) * signedWidth t (circleWidth R (horizontalRadius R t)) +
          σ * signedWidth t (sectorWidth R (horizontalRadius R t))) := by
  apply Complex.ext
  · rfl
  · change (if t ≤ 1 / 2 then -interpolatedWidth R σ (horizontalRadius R t)
      else interpolatedWidth R σ (horizontalRadius R t)) =
      (1 - σ) * signedWidth t (circleWidth R (horizontalRadius R t)) +
        σ * signedWidth t (sectorWidth R (horizontalRadius R t))
    unfold signedWidth interpolatedWidth
    by_cases ht : t ≤ 1 / 2 <;> simp only [ht, ite_true, ite_false]
    all_goals ring

private theorem interpolatedContour_contDiffOn (a R σ : ℝ) (hR : 0 < R) {s : Set ℝ}
    (hs : s ⊆ UnitSegment) (cap : Bool)
    (hcap : ∀ t ∈ s, if cap then R * Real.cos φ ≤ horizontalRadius R t
      else horizontalRadius R t ≤ R * Real.cos φ)
    (hside : cap = false → (∀ t ∈ s, t ≤ 1 / 2) ∨ (∀ t ∈ s, 1 / 2 < t)) :
    ContDiffOn ℝ 1 (interpolatedContour a R σ) s := by
  have hx : ContDiffOn ℝ 1 (horizontalRadius R) s := by unfold horizontalRadius; fun_prop
  have hc : ContDiffOn ℝ 1 (fun t => -(R / 2 * Real.sin (2 * Real.pi * t))) s := by fun_prop
  have hy : ContDiffOn ℝ 1 (fun t => signedWidth t (sectorWidth R (horizontalRadius R t))) s := by
    cases cap
    · rcases hside rfl with hl | hr
      · refine (show ContDiffOn ℝ 1 (fun t => -(horizontalRadius R t * Real.tan φ)) s from
          (hx.mul contDiffOn_const).neg).congr fun t ht => ?_
        rw [(sectorWidth_switch hR (horizontalRadius_mem R hR.le t)).1 (hcap t ht)]
        simp only [signedWidth, hl t ht, ite_true]
      · refine (hx.mul (contDiffOn_const (c := Real.tan φ))).congr fun t ht => ?_
        rw [(sectorWidth_switch hR (horizontalRadius_mem R hR.le t)).1 (hcap t ht)]
        simp only [signedWidth, not_le.mpr (hr t ht), ite_false]
    · have hroot : ContDiffOn ℝ 1 (fun t => Real.sqrt (R + horizontalRadius R t)) s :=
        (contDiffOn_const.add hx).sqrt fun t _ =>
          (add_pos_of_pos_of_nonneg hR (horizontalRadius_mem R hR.le t).1).ne'
      refine ((show ContDiffOn ℝ 1 (fun t => Real.sqrt R * Real.cos (Real.pi * t)) s by fun_prop).mul
        hroot).neg.congr fun t ht => ?_
      rw [(sectorWidth_switch hR (horizontalRadius_mem R hR.le t)).2 (hcap t ht)]
      exact signedWidth_arc R hR.le (hs ht)
  refine (Complex.equivRealProdCLM.symm.contDiff.contDiffOn.comp
    (((contDiffOn_const (c := a)).add hx).prodMk
      (((contDiffOn_const (c := 1 - σ)).mul hc).add ((contDiffOn_const (c := σ)).mul hy))) (fun _ _ => mem_univ _)).congr fun t ht => ?_
  rw [interpolatedContour_eq, signedWidth_circle R hR.le (hs ht)]
  rfl

/-- The bounded homotopy for BCF `vertLines` has a three-piece smooth
partition, with one circular arc between the two rays at the sector endpoint. -/
private theorem interpolatedContour_piecewise_smooth (a R σ : ℝ) (hR : 0 < R) :
    ∃ (m : ℕ) (u : Fin (m + 2) → ℝ), StrictMono u ∧ u 0 = 0 ∧ u (Fin.last (m + 1)) = 1 ∧
      ∀ i : Fin (m + 1), ContDiffOn ℝ 1 (interpolatedContour a R σ) (Icc (u i.castSucc) (u i.succ)) := by
  obtain ⟨s, hs, hswitch⟩ := exists_sector_switch R hR
  let u : Fin 4 → ℝ := ![0, s, 1 - s, 1]
  have hfirst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) :
      horizontalRadius R t ≤ R * Real.cos φ := by
    rw [← hswitch]
    exact (horizontalRadius_strictMono R hR).monotoneOn ⟨ht.1, ht.2.trans hs.2.le⟩
      ⟨hs.1.le, hs.2.le⟩ ht.2
  have hmiddle (t : ℝ) (ht : t ∈ Icc s (1 - s)) :
      R * Real.cos φ ≤ horizontalRadius R t := by
    rw [← hswitch]
    by_cases h : t ≤ 1 / 2
    · exact (horizontalRadius_strictMono R hR).monotoneOn ⟨hs.1.le, hs.2.le⟩
        ⟨hs.1.le.trans ht.1, h⟩ ht.1
    · rw [← horizontalRadius_antipodal R t]
      exact (horizontalRadius_strictMono R hR).monotoneOn ⟨hs.1.le, hs.2.le⟩
        ⟨by linarith [ht.2, hs.1], by linarith [le_of_not_ge h]⟩ (by linarith [ht.2])
  have hlast (t : ℝ) (ht : t ∈ Icc (1 - s) 1) :
      horizontalRadius R t ≤ R * Real.cos φ := by
    rw [← horizontalRadius_antipodal R t]
    exact hfirst _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨2, u, ?_, rfl, rfl, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> dsimp [u] <;> linarith [hs.1, hs.2]
  · intro i
    fin_cases i
    · change ContDiffOn ℝ 1 _ (Icc 0 s)
      exact interpolatedContour_contDiffOn a R σ hR
        (fun _ ht => ⟨ht.1, by linarith [ht.2, hs.2]⟩) false hfirst
        (fun _ => Or.inl fun _ ht => ht.2.trans hs.2.le)
    · change ContDiffOn ℝ 1 _ (Icc s (1 - s))
      exact interpolatedContour_contDiffOn a R σ hR
        (fun _ ht => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.1]⟩)
        true hmiddle (fun h => Bool.noConfusion h)
    · change ContDiffOn ℝ 1 _ (Icc (1 - s) 1)
      exact interpolatedContour_contDiffOn a R σ hR
        (fun _ ht => ⟨by linarith [ht.1, hs.2], ht.2⟩) false hlast
        (fun _ => Or.inr fun _ ht => by linarith [ht.1, hs.2])

private theorem interpolatedContour_zero (a R t : ℝ) (hR : 0 ≤ R) (ht : t ∈ UnitSegment) :
    interpolatedContour a R 0 t = circleMap ((a + R / 2 : ℝ) : ℂ) (-R / 2) (2 * Real.pi * t) := by
  rw [interpolatedContour_eq, signedWidth_circle R hR ht]
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  unfold circleMap
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  apply Complex.ext
  · simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.re_ofReal_mul]
    unfold horizontalRadius
    ring
  · simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_im, Complex.ofReal_re, zero_add, Complex.im_ofReal_mul]
    ring

/-- The circles at the start of the bounded deformation satisfy the
nesting and pole conditions of Borodin–Corwin `prop8tzero`. -/
private theorem vertLines_initial_circles {k : ℕ} (q : QParameter)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1)
    (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) :
    let c := fun i => (((a i).1 + R / 2 : ℝ) : ℂ)
    0 < R / 2 ∧ (∀ i, (0 : ℂ) ∉ closedBall (c i) (R / 2)) ∧
      (∀ i, (1 : ℂ) ∈ ball (c i) (R / 2)) ∧
      ∀ i j, i < j → ∀ w ∈ closedBall (c j) (R / 2), (q.1 : ℂ) * w ∈ ball (c i) (R / 2) := by
  intro c
  have hlarge := (div_le_iff₀ (sub_pos.mpr q.2.2)).mp hR
  have hR0 := (div_pos two_pos (sub_pos.mpr q.2.2)).le.trans hR
  have hR2 : 2 ≤ R := hlarge.trans (mul_le_of_le_one_right hR0 (by linarith [q.2.1]))
  refine ⟨by linarith, fun i => ?_, fun i => ?_, ?_⟩
  · rw [mem_closedBall_iff_norm, zero_sub, norm_neg]
    change ¬ ‖(((a i).1 + R / 2 : ℝ) : ℂ)‖ ≤ R / 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(a i).2.1])]
    linarith [(a i).2.1]
  · rw [mem_ball_iff_norm]
    change ‖(1 : ℂ) - (((a i).1 + R / 2 : ℝ) : ℂ)‖ < R / 2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [(a i).2.2], by linarith [(a i).2.1]⟩
  · intro i j hij w hw
    rw [mem_ball_iff_norm, mem_closedBall_iff_norm] at *
    let δ := q.1 * (a j).1 - (a i).1
    have hδ : 0 < δ := sub_pos.mpr (ha i j hij)
    have hδ' : δ < 1 := by
      have h := mul_lt_of_lt_one_left (a j).2.1 q.2.2
      dsimp only [δ]
      linarith [(a i).2.1, (a j).2.2]
    have he : (q.1 : ℂ) * w - c i =
        (q.1 : ℂ) * (w - c j) + ((δ - (1 - q.1) * (R / 2) : ℝ) : ℂ) := by
      dsimp only [c, δ]
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q.2.1.le, Complex.norm_real,
      Real.norm_eq_abs]
    have ha : |δ - (1 - q.1) * (R / 2)| < (1 - q.1) * (R / 2) :=
      abs_lt.mpr ⟨by linarith only [hδ], by nlinarith only [hδ', hlarge]⟩
    nlinarith only [ha, mul_le_mul_of_nonneg_left hw q.2.1.le]

end
end
