module

public import PathLaws.Polymer.OCY.OcyQInnerContour
public import PathLaws.Polymer.OCY.OcyQScaledGeometry
public import PathLaws.Polymer.OCY.OcyQIntegrandLimit
public import PathLaws.Polymer.OCY.OcyQLogRay

@[expose] public section

/-! The rescaled BCF kernel and its pointwise limit in Astra §2. -/

open Filter MeasureTheory Set
open scoped Topology
open PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

private theorem q_outer_point_coordinates (a r : ℝ) :
    let w := (qLaplaceContour a r).1
    a ≤ w.re ∧ |w.im| = Real.tan (Real.pi / 8) * (w.re - a) := by
  let φ := Real.pi / 8
  have hφ : 0 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφ' : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ, Real.pi_pos], hφ'⟩
  have hs : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith [Real.pi_pos])
  simp only [qLaplaceContour, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, zero_sub, add_zero, abs_neg, abs_mul, abs_of_pos hs]
  change a ≤ a + Real.cos φ * |r| ∧
    Real.sin φ * |r| = Real.tan φ * (a + Real.cos φ * |r| - a)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hc.le (abs_nonneg _)), ?_⟩
  rw [Real.tan_eq_sin_div_cos, add_sub_cancel_left, ← mul_assoc, div_mul_cancel₀ _ hc.ne']

private theorem q_inner_admissible_of_near_contraction
    {a k l ρ η : ℝ} {w z : ℂ} (ha : 0 < a) (hk : 0 < k) (hkl : k < l)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hw : a ≤ w.re) (hw' : |w.im| = k * (w.re - a))
    (hηk : (1 + k) * η < k * a) (hηl : (1 + l) * η < (l - k) * a)
    (hz : ‖z - (ρ : ℂ) * w‖ ≤ (1 - ρ) * η) :
    z.re < a + |z.im| / k ∧ |(z - w).im| < -(z - w).re * l := by
  let e := z - (ρ : ℂ) * w
  have hzre : z.re = ρ * w.re + e.re := by
    simp only [e, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hzim : z.im = ρ * w.im + e.im := by
    simp only [e, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    ring
  have her := (Complex.abs_re_le_norm e).trans hz
  have hei := (Complex.abs_im_le_norm e).trans hz
  -- The unrotated contraction lies to the left of the outer rays.
  have hbase := mul_lt_mul_of_pos_left hηk (sub_pos.mpr hρ')
  have him : ρ * |w.im| ≤ |z.im| + |e.im| := by
    have hE : z.im - e.im = ρ * w.im := by rw [hzim]; ring
    rw [← abs_of_nonneg hρ, ← abs_mul, ← hE, sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le z.im (-e.im)
  constructor
  · have hgoal : z.re - a < |z.im| / k := by
      rw [lt_div_iff₀ hk, hzre]
      have hre := (abs_le.mp her).2
      rw [hw'] at him
      nlinarith only [hbase, him, hei, mul_le_mul_of_nonneg_left hre hk.le]
    linarith only [hgoal]
  -- The displacement from the original point fits in the wider leftward sector.
  · have hl := hk.trans hkl
    have hp : |(z - w).im| ≤ (1 - ρ) * |w.im| + |e.im| := by
      rw [Complex.sub_im, hzim, show ρ * w.im + e.im - w.im =
        -((1 - ρ) * w.im) + e.im by ring]
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hρ')]
    rw [hw'] at hp
    rw [Complex.sub_re, hzre]
    have herr := mul_le_mul_of_nonneg_left (abs_le.mp her).2 hl.le
    have hroom := mul_lt_mul_of_pos_left hηl (sub_pos.mpr hρ')
    have hmargin := mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ'.le) (sub_nonneg.mpr hkl.le))
      (sub_nonneg.mpr hw)
    have hka := mul_pos (mul_pos (sub_pos.mpr hρ') hk) ha
    nlinarith only [hp, herr, hroom, hmargin, hka, hei]

/-- BCF `contoursrem` gives an inner contour for every positive mesh. Choose
a small image radius on the wings and a small rotation on the detour. -/
private theorem bcf_q_admissible_inner_contour (ε : PositiveTime) :
    ∃ (R δ : ℝ → ℝ), qLaplaceContourAdmissible (qWhittakerQ ε) (qWhittakerQ ε).1 R δ := by
  let q := qWhittakerQ ε
  let k := Real.tan (Real.pi / 8)
  let l := Real.tan (Real.pi / 4 - Real.pi / 16)
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hkl : k < l := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hl := hk.trans hkl
  -- Choose an error allowance that works for both admissibility inequalities.
  let η := min (k * q.1 / (2 * (1 + k))) ((l - k) * q.1 / (2 * (1 + l)))
  have hη : 0 < η := lt_min (div_pos (mul_pos hk q.2.1) (by positivity))
    (div_pos (mul_pos (sub_pos.mpr hkl) q.2.1) (by positivity))
  have hηk : (1 + k) * η < k * q.1 := by
    have h := (le_div_iff₀ (show 0 < 2 * (1 + k) by positivity)).mp
      (min_le_left (k * q.1 / (2 * (1 + k))) ((l - k) * q.1 / (2 * (1 + l))))
    nlinarith only [h, mul_pos hk q.2.1]
  have hηl : (1 + l) * η < (l - k) * q.1 := by
    have h := (le_div_iff₀ (show 0 < 2 * (1 + l) by positivity)).mp
      (min_le_right (k * q.1 / (2 * (1 + k))) ((l - k) * q.1 / (2 * (1 + l))))
    nlinarith only [h, mul_pos (sub_pos.mpr hkl) q.2.1]
  have hηq : η < q.1 := by
    have h := mul_pos hη (show 0 < (1 : ℝ) by norm_num)
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hk.le
    nlinarith only [hηk, hm, h]
  let M := fun r => ‖(qLaplaceContour q.1 r).1‖
  let R := fun r => 1 + Real.log (M r / η) / ε.1
  let δ := fun r => (1 - Real.exp (-(ε.1 / 2))) * η / (ε.1 * M r)
  refine ⟨R, δ, ?_⟩
  intro r
  let w := (qLaplaceContour q.1 r).1
  obtain ⟨hw, hwi⟩ := q_outer_point_coordinates q.1 r
  have hM : q.1 ≤ M r := hw.trans (Complex.re_le_norm w)
  have hMp := q.2.1.trans_le hM
  have hR : 1 / 2 < R r := by
    have h := Real.log_nonneg ((le_div_iff₀ hη).2 (by simpa only [one_mul] using hηq.le.trans hM))
    exact (by norm_num : (1 / 2 : ℝ) < 1).trans_le
      (le_add_of_nonneg_right (div_nonneg h ε.2.le))
  have hρ₀ : Real.exp (-(ε.1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ε.2 (by norm_num)))
  have hδ : 0 < δ r :=
    div_pos (mul_pos (sub_pos.mpr hρ₀) hη) (mul_pos ε.2 hMp)
  refine ⟨hR, hδ, fun t => ?_⟩
  let s := (mellinBarnesLine (R r) (δ r) t).1
  let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
  change z.re < q.1 + |z.im| / k ∧ |(z - w).im| < -(z - w).re * l
  have hlog : Real.log q.1 = -ε.1 := Real.log_exp _
  have hseg : s.re = R r ∨ (1 / 2 ≤ s.re ∧ |s.im| ≤ δ r) := by
    by_cases ht : t ∈ Ico (0 : ℝ) 3
    · have hb := (bcf_ocy_detour_bounds hR.le hδ ht).1
      exact Or.inr ⟨hb.1, hb.2.2⟩
    ·
      rcases lt_or_ge t 0 with ht₀ | ht₀
      · exact Or.inl (by simp [s, mellinBarnesLine, ht₀, Complex.mul_re])
      · exact Or.inl (by
          have ht₃ : 3 ≤ t := le_of_not_gt (fun h => ht ⟨ht₀, h⟩)
          simp [s, mellinBarnesLine, not_lt.mpr ht₀, not_lt.mpr ht₃,
            show ¬ t < 1 by linarith only [ht₃], show ¬ t < 2 by linarith only [ht₃],
            Complex.mul_re])
  rcases hseg with hs | ⟨hx, hy⟩
  · -- On a wing, compare the image with zero using its small radius.
    apply q_inner_admissible_of_near_contraction q.2.1 hk hkl le_rfl zero_lt_one hw hwi hηk hηl
    have hrad : ‖z‖ = Real.exp (-ε.1) * η := by
      simp only [z, norm_mul, Complex.norm_exp, hlog, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hs]
      rw [show -ε.1 * R r = -ε.1 - Real.log (M r / η) by
        dsimp only [R]; field_simp [ε.2.ne']; ring,
        Real.exp_sub, Real.exp_log (div_pos hMp hη), div_div_eq_mul_div]
      change Real.exp (-ε.1) * η / M r * M r = _
      rw [div_mul_cancel₀ _ hMp.ne']
    simpa only [Complex.ofReal_zero, zero_mul, sub_zero, one_mul, hrad] using
      mul_le_of_le_one_left hη.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε.2.le))
  · -- On the detour, the contraction dominates the change caused by rotation.
    let ρ := Real.exp (-ε.1 * s.re)
    let U := Complex.exp (Complex.I * ((-ε.1 * s.im : ℝ) : ℂ))
    have hρ : 0 < ρ := Real.exp_pos _
    have hρ₁ : ρ ≤ Real.exp (-(ε.1 / 2)) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg ε.2.le (sub_nonneg.mpr hx)])
    have hsplit : (Real.log q.1 : ℂ) * s =
        ((-ε.1 * s.re : ℝ) : ℂ) + Complex.I * ((-ε.1 * s.im : ℝ) : ℂ) := by
      rw [hlog]
      apply Complex.ext <;> simp
    have hz : z = (ρ : ℂ) * (U * w) := by
      dsimp only [z, ρ, U]
      rw [hsplit, Complex.exp_add, Complex.ofReal_exp, mul_assoc]
    have hchord : ‖U - 1‖ ≤ ε.1 * |s.im| := by
      simpa only [U, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ε.2] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -ε.1 * s.im))
    refine q_inner_admissible_of_near_contraction q.2.1 hk hkl hρ.le
      (hρ₁.trans_lt hρ₀) hw hwi hηk hηl ?_
    rw [hz, ← mul_sub, ← sub_one_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hρ.le]
    calc
      ρ * (‖U - 1‖ * ‖w‖) ≤ 1 * ((ε.1 * δ r) * M r) :=
        mul_le_mul (hρ₁.trans hρ₀.le)
          (mul_le_mul_of_nonneg_right (hchord.trans (mul_le_mul_of_nonneg_left hy ε.2.le))
            (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = (1 - Real.exp (-(ε.1 / 2))) * η := by
        dsimp only [δ]
        field_simp [ε.2.ne', hMp.ne']
      _ ≤ (1 - ρ) * η := mul_le_mul_of_nonneg_right (sub_le_sub_left hρ₁ _) hη.le

private theorem scaled_integrand_eq (N : ℕ) (τ u ε : PositiveTime) (r r' t : ℝ) :
    bcfQScaledIntegrand N τ u ε r r' t =
      (ε.1 : ℂ) * qFredholmIntegrand N (qWhittakerQ ε) (qWhittakerGamma τ ε)
        (bcfQScaledZeta N τ ε u) (qWhittakerQ ε).1 (fun _ => bcfQScaledOffset ε r)
        (fun _ => bcfQScaledHeight ε r) (ε.1 * r) (ε.1 * r') t := by
  unfold bcfQScaledIntegrand qFredholmIntegrand
  simp only [mul_div_cancel_left₀ _ ε.2.ne']

private theorem scaled_integrand_measurable (N : ℕ) (τ u ε : PositiveTime) :
    Measurable (fun p : ℝ × ℝ × ℝ => bcfQScaledIntegrand N τ u ε p.1 p.2.1 p.2.2) := by
  let q := qWhittakerQ ε
  -- The outer vertex convention and the four inner breaks are Borel.
  have hw : Measurable (qLaplaceContour q.1) := by
    unfold qLaplaceContour
    dsimp only
    exact (by fun_prop : Measurable (fun t : ℝ =>
      ((q.1 + Real.cos (Real.pi / 8) * |t| : ℝ) : ℂ) -
        ((Real.sin (Real.pi / 8) * t : ℝ) : ℂ) * Complex.I)).prodMk
      ((Measurable.piecewise measurableSet_Iio measurable_const measurable_const).sub
        measurable_const)
  have hw₁ := hw.comp (show Measurable (fun p : ℝ × ℝ × ℝ => ε.1 * p.1) by fun_prop)
  have hw₂ := hw.comp (show Measurable (fun p : ℝ × ℝ × ℝ => ε.1 * p.2.1) by fun_prop)
  let R := fun p : ℝ × ℝ × ℝ => bcfQScaledOffset ε p.1
  let d := fun p : ℝ × ℝ × ℝ => bcfQScaledHeight ε p.1
  have hlog := Complex.measurable_log.comp hw₁.fst
  have hR : Measurable R := by
    unfold R bcfQScaledOffset bcfQLogPoint
    change Measurable (fun p : ℝ × ℝ × ℝ =>
      2 - (Complex.log (qLaplaceContour q.1 (ε.1 * p.1)).1 / (Real.log q.1 : ℂ)).re)
    exact measurable_const.sub (Complex.continuous_re.measurable.comp (hlog.div_const _))
  have hd : Measurable d := by
    unfold d bcfQScaledHeight
    exact measurable_const.div hw₁.fst.norm
  have ht : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.snd
  have hs : Measurable (fun p : ℝ × ℝ × ℝ => mellinBarnesLine (R p) (d p) p.2.2) := by
    unfold mellinBarnesLine
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    exact Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) (by fun_prop)
  -- Gamma is continuous off its countable pole set and the Pochhammer product is continuous.
  have hGamma : Measurable Complex.Gamma := by
    apply ContinuousOn.measurable_of_countable_compl
      (s := (range fun n : ℕ => -(n : ℂ))ᶜ)
    · intro z hz
      exact (Complex.continuousAt_Gamma z fun n e => hz ⟨n, e.symm⟩).continuousWithinAt
    · simpa only [compl_compl] using countable_range (fun n : ℕ => -(n : ℂ))
  have hP := (continuous_qPochhammerInf q).measurable
  let w := fun p : ℝ × ℝ × ℝ => qLaplaceContour q.1 (ε.1 * p.1)
  let w' := fun p : ℝ × ℝ × ℝ => qLaplaceContour q.1 (ε.1 * p.2.1)
  let s := fun p : ℝ × ℝ × ℝ => mellinBarnesLine (R p) (d p) p.2.2
  have hwm : Measurable w := hw₁
  have hwm' : Measurable w' := hw₂
  have hsm : Measurable s := hs
  simp only [scaled_integrand_eq, qFredholmIntegrand]
  change Measurable (fun p : ℝ × ℝ × ℝ =>
    let z := Complex.exp ((Real.log q.1 : ℂ) * (s p).1) * (w p).1
    (ε.1 : ℂ) * (Complex.Gamma (-(s p).1) * Complex.Gamma (1 + (s p).1) *
      Complex.exp ((Real.log (-(bcfQScaledZeta N τ ε u).1) : ℂ) * (s p).1) *
      Complex.exp (((qWhittakerGamma τ ε).1 : ℂ) * (z - (w p).1)) / (z - (w' p).1) *
      (qPochhammerInf q z / qPochhammerInf q (w p).1) ^ (N + 1) *
      (s p).2 * (w p).2 / (2 * Real.pi * Complex.I) ^ 2))
  dsimp only
  fun_prop

private theorem classical_mellin_avoids_poles (r t : ℝ) :
    let s := (mellinBarnesLine (2 - (bcfOcyContour r).1.re) (Real.tan (Real.pi / 8) / 4) t).1
    (∀ n : ℕ, -s ≠ -(n : ℂ)) ∧ (∀ n : ℕ, 1 + s ≠ -(n : ℂ)) := by
  let R := 2 - (bcfOcyContour r).1.re
  let d := Real.tan (Real.pi / 8) / 4
  let s := (mellinBarnesLine R d t).1
  have hc : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hR : 1 / 2 ≤ R := by
    simp only [R, bcfOcyContour, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero]
    linarith only [mul_nonneg hc (abs_nonneg r)]
  have hd : 0 < d := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) (by norm_num)
  have hs : 1 / 2 ≤ s.re ∧ (s.im ≠ 0 ∨ s.re = 1 / 2) := by
    by_cases ht₀ : t < 0
    · simp [s, mellinBarnesLine, ht₀, Complex.mul_re, Complex.mul_im,
        (sub_neg.mpr (ht₀.trans hd)).ne]
      simpa only [one_div] using hR
    by_cases ht₃ : t < 3
    · obtain ⟨hb, hp, _⟩ := bcf_ocy_detour_bounds hR hd ⟨le_of_not_gt ht₀, ht₃⟩
      exact ⟨hb.1, hp.imp_left (fun hi => abs_pos.mp (hd.trans_le hi))⟩
    · have ht : 0 < t - 3 + d := by linarith only [le_of_not_gt ht₃, hd]
      simp [s, mellinBarnesLine, ht₀, ht₃, show ¬ t < 1 by linarith only [le_of_not_gt ht₃],
        show ¬ t < 2 by linarith only [le_of_not_gt ht₃], Complex.mul_re, Complex.mul_im, ht.ne']
      simpa only [one_div] using hR
  change (∀ n : ℕ, -s ≠ -(n : ℂ)) ∧ (∀ n : ℕ, 1 + s ≠ -(n : ℂ))
  constructor
  · intro n hn
    have he := neg_injective hn
    rcases hs.2 with hi | hr
    · exact hi (by simpa only [Complex.natCast_im] using congrArg Complex.im he)
    · have hh : (2 * n : ℕ) = 1 := by
        exact_mod_cast (show (2 : ℝ) * (n : ℝ) = 1 by
          have hn' : s.re = (n : ℝ) := by
            simpa only [Complex.natCast_re] using congrArg Complex.re he
          linarith only [hr, hn'])
      omega
  · intro n hn
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith only [hs.1, hre, Nat.cast_nonneg (α := ℝ) n]

private theorem classical_outer_avoids_poles (r : ℝ) (n : ℕ) :
    (bcfOcyContour r).1 ≠ -(n : ℂ) := by
  intro h
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hi := congrArg Complex.im h
  simp only [bcfOcyContour, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add,
    Complex.neg_im, Complex.natCast_im, neg_zero] at hi
  have hr := (mul_eq_zero.mp hi).resolve_left hs.ne'
  have he : (1 : ℝ) = -(n : ℝ) := by
    simpa [hr, bcfOcyContour] using congrArg Complex.re h
  linarith only [he, Nat.cast_nonneg (α := ℝ) n]

private theorem scaled_outer_eq_exp (ε : PositiveTime) (r : ℝ) :
    Complex.exp (-((ε.1 : ℂ) * bcfQLogPoint ε r)) =
      (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1 := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  have hre : q.1 ≤ w.re := (q_outer_point_coordinates q.1 (ε.1 * r)).1
  have hw : w ≠ 0 :=
    fun h => q.2.1.not_ge (by simpa only [h, Complex.zero_re] using hre)
  change Complex.exp (-((ε.1 : ℂ) * (Complex.log w / (Real.log q.1 : ℂ)))) = w
  rw [show Real.log q.1 = -ε.1 from Real.log_exp _, Complex.ofReal_neg, ← neg_mul,
    mul_div_cancel₀ _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ε.2.ne')),
    Complex.exp_log hw]

private theorem scaled_integrand_tendsto (N : ℕ) (τ u : PositiveTime) (r r' t : ℝ) :
    Tendsto (fun ε : PositiveTime => bcfQScaledIntegrand N τ u ε r r' t)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (bcfOcyIntegrand N τ u r r' t)) := by
  let l := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  have : l.NeBot := by
    apply Filter.comap_neBot_iff_compl_range.mpr
    rw [Subtype.range_val]
    exact Eventually.frequently self_mem_nhdsWithin
  have he : Tendsto (Subtype.val : PositiveTime → ℝ) l (𝓝[>] 0) := tendsto_comap
  have he₀ := he.mono_right nhdsWithin_le_nhds
  let w := fun ε : PositiveTime => (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1
  let v := bcfOcyContour r
  let S := 2 - v.1.re
  let Δ := Real.tan (Real.pi / 8) / 4
  -- The logarithmic ray converges, and the untransformed ray tends to one.
  have hv := bcf_q_log_point_tendsto r
  have hq : Tendsto (fun ε : PositiveTime => (qWhittakerQ ε).1) l (𝓝 1) := by
    simpa only [qWhittakerQ, neg_zero, Real.exp_zero] using he₀.neg.rexp
  have hw : Tendsto w l (𝓝 1) := by
    have hE := ((Complex.continuous_ofReal.continuousAt.tendsto.comp he₀).mul hv).neg.cexp
    simpa only [Function.comp_apply, scaled_outer_eq_exp, w, Complex.ofReal_zero,
      zero_mul, neg_zero, Complex.exp_zero] using hE
  -- With t fixed, the segment choice is fixed and both coordinates and the tangent converge.
  have hR : Tendsto (fun ε : PositiveTime => bcfQScaledOffset ε r) l (𝓝 S) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hv).const_sub 2
  have hd : Tendsto (fun ε : PositiveTime => bcfQScaledHeight ε r) l (𝓝 Δ) := by
    simpa only [Pi.div_def, bcfQScaledHeight, w, Δ, mul_one, norm_one, div_one] using
      (hq.const_mul Δ).div hw.norm (by norm_num)
  have hline : Continuous (fun p : ℝ × ℝ => mellinBarnesLine p.1 p.2 t) := by
    unfold mellinBarnesLine
    split_ifs <;> fun_prop
  have hP := hline.continuousAt.tendsto.comp (hR.prodMk_nhds hd)
  obtain ⟨hm, hp⟩ := classical_mellin_avoids_poles r t
  have hgap := bcf_ocy_classical_contour_denominator_bound r r' t
  have hc : 0 < 1 / (4 * (1 + 1 / Real.tan (Real.pi / 8))) := by
    have ht : 0 < Real.tan (Real.pi / 8) := Real.tan_pos_of_pos_of_lt_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    positivity
  -- Combine the four factor limits with the limiting Mellin and Cauchy geometry.
  have hfixed := bcf_q_fixed_kernel_integrand_joint_tendsto he hv (bcf_q_log_point_tendsto r')
    hP (classical_outer_avoids_poles r) N τ u hm hp (norm_pos_iff.mp (hc.trans_le hgap))
  have htan : Tendsto (fun ε : PositiveTime => v.2 / w ε) l (𝓝 v.2) := by
    simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hw one_ne_zero
  -- Convert the logarithmic Jacobian to the real dilation and restore the outer tangent.
  have h : Tendsto (fun ε : PositiveTime =>
      bcf_ocy_fixedKernelIntegrand N ε (qWhittakerGamma τ ε) (bcfQScaledZeta N τ ε u)
        (bcfQScaledOffset ε r) (bcfQScaledHeight ε r) (bcfQLogPoint ε r, bcfQLogPoint ε r') t *
        (v.2 / w ε)) l (𝓝 (bcfOcyIntegrand N τ u r r' t)) := by
    simpa only [bcfOcyIntegrand, div_mul_eq_mul_div] using hfixed.mul htan
  refine h.congr fun ε => ?_
  have htangent : (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).2 = -v.2 := by
    have hsign : ε.1 * r < 0 ↔ r < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (b := r) (c := 0) ε.2)
    simp only [qLaplaceContour, v, bcfOcyContour, hsign]
    split_ifs <;> ring
  have hinner (z : ℂ) :
      Complex.exp (-((ε.1 : ℂ) * (bcfQLogPoint ε r + z))) =
        Complex.exp ((Real.log (qWhittakerQ ε).1 : ℂ) * z) * w ε := by
    rw [show Real.log (qWhittakerQ ε).1 = -ε.1 from Real.log_exp _, Complex.ofReal_neg,
      neg_mul, mul_add, neg_add, Complex.exp_add, scaled_outer_eq_exp, mul_comm]
  have hwn : w ε ≠ 0 := by
    rw [show w ε = _ from (scaled_outer_eq_exp ε r).symm]
    exact Complex.exp_ne_zero _
  simp only [scaled_integrand_eq, qFredholmIntegrand, bcf_ocy_fixedKernelIntegrand,
    hinner, scaled_outer_eq_exp, htangent, div_eq_mul_inv]
  have hcancel : w ε * (w ε)⁻¹ = 1 := mul_inv_cancel₀ hwn
  -- Group all factors other than the logarithmic Jacobian and its correction.
  rw [← mul_one ((ε.1 : ℂ) * _), ← hcancel]
  ring

/-- BCF `445` and Astra §2, items 1 and 3. Real dilation preserves the entries
with their change-of-variable factor and gives the classical pointwise integrand limit. -/
theorem bcf_q_scaled_integrand_data (N : ℕ) (τ u : PositiveTime) :
    (∀ ε : PositiveTime, Measurable (fun p : ℝ × ℝ × ℝ =>
      bcfQScaledIntegrand N τ u ε p.1 p.2.1 p.2.2)) ∧
    (∀ r r' t : ℝ, Tendsto (fun ε : PositiveTime => bcfQScaledIntegrand N τ u ε r r' t)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (bcfOcyIntegrand N τ u r r' t))) ∧
    ∃ ε₀ > (0 : ℝ), ∀ (ε : PositiveTime), ε.1 < ε₀ →
      ∃ h : ∀ r r', Integrable (bcfQScaledIntegrand N τ u ε r r'),
        ∀ (R δ : ℝ → ℝ), qLaplaceContourAdmissible (qWhittakerQ ε) (qWhittakerQ ε).1 R δ →
        ∀ hK : ∀ r r', Integrable (qFredholmIntegrand N (qWhittakerQ ε)
          (qWhittakerGamma τ ε) (bcfQScaledZeta N τ ε u) (qWhittakerQ ε).1 R δ r r'),
        ∀ r r', bcfQScaledKernel N τ u ε h r r' =
          (ε.1 : ℂ) * qFredholmKernel N (qWhittakerQ ε) (qWhittakerGamma τ ε)
            (bcfQScaledZeta N τ ε u) (qWhittakerQ ε).1 R δ hK (ε.1 * r) (ε.1 * r') := by
  refine ⟨scaled_integrand_measurable N τ u, scaled_integrand_tendsto N τ u, ?_⟩
  obtain ⟨c, hc, _C, _, ε₀, hε₀, hgeom⟩ := bcf_q_scaled_geometry
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  -- The admissible witness starts the deformation; the scaled strip has a uniform gap.
  obtain ⟨R₀, δ₀, hadm₀⟩ := bcf_q_admissible_inner_contour ε
  have hshift (R δ : ℝ → ℝ)
      (hadm : qLaplaceContourAdmissible (qWhittakerQ ε) (qWhittakerQ ε).1 R δ)
      (r r' : ℝ) := by
    obtain ⟨_, hd, _, _, _, hstrip, _⟩ := hgeom ε hε r r'
    exact bcf_ocy_q_inner_contour_to_height N ε (qWhittakerGamma τ ε) (bcfQScaledZeta N τ ε u)
      R δ hadm (ε.1 * r) (ε.1 * r') (bcfQScaledHeight ε r) hd
      (fun s hx hy => norm_pos_iff.mp ((mul_pos hc ε.2).trans_le (hstrip s hx hy)))
  -- Specialize to the starting contour to obtain a witness for every scaled row.
  have h (r r' : ℝ) : Integrable (bcfQScaledIntegrand N τ u ε r r') := by
    rw [show bcfQScaledIntegrand N τ u ε r r' = _ from
      funext (scaled_integrand_eq N τ u ε r r')]
    exact (hshift R₀ δ₀ hadm₀ r r').2.1.const_mul _
  refine ⟨h, fun R δ hadm hK r r' => ?_⟩
  -- The same deformation identifies the entry for each admissible input witness.
  simp only [bcfQScaledKernel, qFredholmKernel, scaled_integrand_eq, integral_const_mul]
  exact congrArg ((ε.1 : ℂ) * ·) (hshift R δ hadm r r').2.2.symm

end KPZErgodicity.GridTail
