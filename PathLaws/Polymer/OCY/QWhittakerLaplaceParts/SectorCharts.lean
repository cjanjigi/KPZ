module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorDeformation
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds

@[expose] public section

section
open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def sectorBreak (s : ℝ) : Fin 5 → ℝ := ![0, s, 1 / 2, 1 - s, 1]

private def sectorParameter (R : ℝ) (j : Fin 4) (t : ℝ) : ℝ :=
  ![horizontalRadius R t / Real.cos φ, -Real.arccos (horizontalRadius R t / R),
    Real.arccos (horizontalRadius R t / R), -(horizontalRadius R t / Real.cos φ)] j

private def sectorLower (R : ℝ) : Fin 4 → ℝ := ![0, -φ, 0, -R]

private def sectorUpper (R : ℝ) : Fin 4 → ℝ := ![R, 0, φ, 0]

private def sectorCap (j : Fin 4) : Bool := decide (j = 1 ∨ j = 2)

private theorem horizontalRadius_zero (R : ℝ) : horizontalRadius R 0 = 0 := by
  simp [horizontalRadius]

private theorem horizontalRadius_half (R : ℝ) : horizontalRadius R (1 / 2) = R := by
  rw [horizontalRadius, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  ring

private theorem sectorBreak_strictMono {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMono (sectorBreak s) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j <;> dsimp [sectorBreak] <;> linarith [hs.1, hs.2]

private theorem horizontalRadius_strictAntiOn (R : ℝ) (hR : 0 < R) :
    StrictAntiOn (horizontalRadius R) (Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [← horizontalRadius_antipodal R x, ← horizontalRadius_antipodal R y]
  exact horizontalRadius_strictMono R hR
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

private theorem radiusRatio_mem (R : ℝ) (hR : 0 < R) (t : ℝ) :
    horizontalRadius R t / R ∈ Icc (-1 : ℝ) 1 := by
  have ht := horizontalRadius_mem R hR.le t
  exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg ht.1 hR.le),
    (div_le_one hR).mpr ht.2⟩

private theorem sectorParameter_mono (R : ℝ) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (j : Fin 4) :
    StrictMonoOn (sectorParameter R j) (Icc (sectorBreak s j.castSucc) (sectorBreak s j.succ)) := by
  have hmono := horizontalRadius_strictMono R hR
  have hanti := horizontalRadius_strictAntiOn R hR
  fin_cases j
  · change StrictMonoOn (fun t => horizontalRadius R t / Real.cos φ) (Icc 0 s)
    intro x hx y hy hxy
    exact div_lt_div_of_pos_right
      (hmono ⟨hx.1, hx.2.trans hs.2.le⟩ ⟨hy.1, hy.2.trans hs.2.le⟩ hxy) cos_φ_pos
  · change StrictMonoOn (fun t => -Real.arccos (horizontalRadius R t / R)) (Icc s (1 / 2))
    intro x hx y hy hxy
    exact neg_lt_neg (Real.strictAntiOn_arccos (radiusRatio_mem R hR x) (radiusRatio_mem R hR y)
      (div_lt_div_of_pos_right
        (hmono ⟨hs.1.le.trans hx.1, hx.2⟩ ⟨hs.1.le.trans hy.1, hy.2⟩ hxy) hR))
  · change StrictMonoOn (fun t => Real.arccos (horizontalRadius R t / R)) (Icc (1 / 2) (1 - s))
    intro x hx y hy hxy
    exact Real.strictAntiOn_arccos (radiusRatio_mem R hR y) (radiusRatio_mem R hR x)
      (div_lt_div_of_pos_right
        (hanti ⟨hx.1, by linarith [hx.2, hs.1]⟩ ⟨hy.1, by linarith [hy.2, hs.1]⟩ hxy) hR)
  · change StrictMonoOn (fun t => -(horizontalRadius R t / Real.cos φ)) (Icc (1 - s) 1)
    intro x hx y hy hxy
    exact neg_lt_neg (div_lt_div_of_pos_right
      (hanti ⟨by linarith [hx.1, hs.2], hx.2⟩ ⟨by linarith [hy.1, hs.2], hy.2⟩ hxy) cos_φ_pos)

private theorem sectorParameter_continuous (R : ℝ) (j : Fin 4) : Continuous (sectorParameter R j) := by
  have hx : Continuous (horizontalRadius R) := by unfold horizontalRadius; fun_prop
  fin_cases j
  · exact hx.div_const _
  · exact (Real.continuous_arccos.comp (hx.div_const _)).neg
  · exact Real.continuous_arccos.comp (hx.div_const _)
  · exact (hx.div_const _).neg

private theorem sectorParameter_endpoints (R : ℝ) (hR : 0 < R) (s : ℝ)
    (hswitch : horizontalRadius R s = R * Real.cos φ) (j : Fin 4) :
    sectorParameter R j (sectorBreak s j.castSucc) = sectorLower R j ∧
      sectorParameter R j (sectorBreak s j.succ) = sectorUpper R j := by
  have hneg : horizontalRadius R (1 - s) = R * Real.cos φ :=
    (horizontalRadius_antipodal R s).trans hswitch
  have h1 : horizontalRadius R 1 = 0 := by
    simpa only [sub_zero, horizontalRadius_zero] using horizontalRadius_antipodal R 0
  have he : Real.arccos (R * Real.cos φ / R) = φ := by
    rw [mul_div_cancel_left₀ _ hR.ne', Real.arccos_cos φ_pos.le (by change Real.pi / 8 ≤ Real.pi; linarith [Real.pi_pos])]
  fin_cases j
  · change horizontalRadius R 0 / Real.cos φ = 0 ∧ horizontalRadius R s / Real.cos φ = R
    rw [horizontalRadius_zero, hswitch, zero_div, mul_div_cancel_right₀ _ cos_φ_pos.ne']
    exact ⟨rfl, rfl⟩
  · change -Real.arccos (horizontalRadius R s / R) = -φ ∧ -Real.arccos (horizontalRadius R (1 / 2) / R) = 0
    rw [hswitch, he, horizontalRadius_half, div_self hR.ne', Real.arccos_one, neg_zero]
    exact ⟨rfl, rfl⟩
  · change Real.arccos (horizontalRadius R (1 / 2) / R) = 0 ∧ Real.arccos (horizontalRadius R (1 - s) / R) = φ
    rw [hneg, he, horizontalRadius_half, div_self hR.ne', Real.arccos_one]
    exact ⟨rfl, rfl⟩
  · change -(horizontalRadius R (1 - s) / Real.cos φ) = -R ∧ -(horizontalRadius R 1 / Real.cos φ) = 0
    rw [hneg, h1, zero_div, neg_zero, mul_div_cancel_right₀ _ cos_φ_pos.ne']
    exact ⟨rfl, rfl⟩

private theorem sectorParameter_bijOn (R : ℝ) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hswitch : horizontalRadius R s = R * Real.cos φ)
    (j : Fin 4) :
    BijOn (sectorParameter R j) (Ioo (sectorBreak s j.castSucc) (sectorBreak s j.succ))
      (Ioo (sectorLower R j) (sectorUpper R j)) := by
  have hm := sectorParameter_mono R hR hs j
  have hc : ContinuousOn (sectorParameter R j) (Icc (sectorBreak s j.castSucc) (sectorBreak s j.succ)) :=
    (sectorParameter_continuous R j).continuousOn
  obtain ⟨hl, hu⟩ := sectorParameter_endpoints R hR s hswitch j
  rw [← hl, ← hu, ← hc.image_Ioo_of_strictMonoOn
    ((sectorBreak_strictMono hs) Fin.castSucc_lt_succ).le hm]
  exact ⟨mapsTo_image _ _, hm.injOn.mono Ioo_subset_Icc_self, surjOn_image _ _⟩

private theorem sectorParameter_deriv (R : ℝ) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (sectorBreak s j.castSucc) (sectorBreak s j.succ)) :
    HasDerivAt (sectorParameter R j) (deriv (sectorParameter R j) t) t ∧
      0 ≤ deriv (sectorParameter R j) t := by
  have hx : DifferentiableAt ℝ (horizontalRadius R) t := by unfold horizontalRadius; fun_prop
  have hd : DifferentiableAt ℝ (sectorParameter R j) t := by
    have harc (ht : horizontalRadius R t < R) :
        DifferentiableAt ℝ (fun t => Real.arccos (horizontalRadius R t / R)) t := by
      have hq : horizontalRadius R t / R < 1 := (div_lt_one hR).mpr ht
      have hnonneg := div_nonneg (horizontalRadius_mem R hR.le t).1 hR.le
      have hArc := (Real.hasDerivAt_arccos (by linarith : horizontalRadius R t / R ≠ -1) hq.ne).differentiableAt
      exact DifferentiableAt.comp (f := fun x => horizontalRadius R x / R) (g := Real.arccos) t hArc
        (hx.div_const R)
    fin_cases j
    · exact hx.div_const _
    · change t ∈ Ioo s (1 / 2) at ht
      apply (harc ?_).neg
      refine lt_of_lt_of_eq ?_ (horizontalRadius_half R)
      exact horizontalRadius_strictMono R hR ⟨hs.1.le.trans ht.1.le, ht.2.le⟩
        (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) ht.2
    · change t ∈ Ioo (1 / 2) (1 - s) at ht
      apply harc
      refine lt_of_lt_of_eq ?_ (horizontalRadius_half R)
      exact horizontalRadius_strictAntiOn R hR (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1)
        ⟨ht.1.le, by linarith [ht.2, hs.1]⟩ ht.1
    · exact (hx.div_const _).neg
  refine ⟨hd.hasDerivAt, ?_⟩
  let J := Icc (sectorBreak s j.castSucc) (sectorBreak s j.succ)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds hJ)]
  exact (sectorParameter_mono R hR hs j).monotoneOn.derivWithin_nonneg

private theorem radius_mul_sin_arccos (R x : ℝ) (hR : 0 < R) :
    R * Real.sin (Real.arccos (x / R)) = Real.sqrt (R ^ 2 - x ^ 2) := by
  rw [Real.sin_arccos, show R * Real.sqrt (1 - (x / R) ^ 2) =
    Real.sqrt (R ^ 2) * Real.sqrt (1 - (x / R) ^ 2) by rw [Real.sqrt_sq hR.le],
    ← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  field_simp

private theorem sector_endpoint_coordinates (a R t : ℝ) :
    (interpolatedContour a R 1 t).re = a + horizontalRadius R t ∧
      (interpolatedContour a R 1 t).im = signedWidth t (sectorWidth R (horizontalRadius R t)) := by
  rw [interpolatedContour_eq]
  simp only [sub_self, zero_mul, one_mul, zero_add, Complex.equivRealProdCLM_symm_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re,
    Complex.mul_I_im, neg_zero, add_zero, and_self]

private theorem sector_ray_coordinates (a x : ℝ) (hx : 0 ≤ x) :
    let u := x / Real.cos φ
    (qLaplaceContour a u).1.re = a + x ∧ (qLaplaceContour a u).1.im = -(x * Real.tan φ) ∧
      (qLaplaceContour a (-u)).1.re = a + x ∧ (qLaplaceContour a (-u)).1.im = x * Real.tan φ := by
  intro u
  have hu : 0 ≤ u := div_nonneg hx cos_φ_pos.le
  have hcu : Real.cos φ * u = x := by
    dsimp only [u]
    rw [mul_comm, div_mul_cancel₀ _ cos_φ_pos.ne']
  have hsu : Real.sin φ * u = x * Real.tan φ := by
    dsimp only [u]
    rw [Real.tan_eq_sin_div_cos]
    ring
  simp only [qLaplaceContour, ← show φ = Real.pi / 8 from rfl, abs_of_nonneg hu, abs_neg,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re,
    Complex.mul_I_im, neg_zero, sub_zero, zero_sub, mul_neg, neg_neg, hcu, hsu, and_self]

private theorem sector_arc_coordinates (a R x : ℝ) (hR : 0 < R) (hx : x ∈ Icc (-1 : ℝ) 1) :
    let θ := Real.arccos x
    (sliceChart a R true (-θ)).1.re = a + R * x ∧
      (sliceChart a R true (-θ)).1.im = -Real.sqrt (R ^ 2 - (R * x) ^ 2) ∧
      (sliceChart a R true θ).1.re = a + R * x ∧
      (sliceChart a R true θ).1.im = Real.sqrt (R ^ 2 - (R * x) ^ 2) := by
  intro θ
  have he : R * Real.sin θ = Real.sqrt (R ^ 2 - (R * x) ^ 2) := by
    simpa only [mul_div_cancel_left₀ _ hR.ne'] using radius_mul_sin_arccos R (R * x) hR
  simp only [sliceChart, ite_true, (sectorPoint_components a R _).1, (sectorPoint_components a R _).2,
    Real.cos_neg, Real.sin_neg, θ, Real.cos_arccos hx.1 hx.2, mul_neg, he, and_self]

-- Compare positions on each of the two rays and each half of the closing arc.
private theorem sectorParameter_position (a R : ℝ) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hswitch : horizontalRadius R s = R * Real.cos φ)
    (j : Fin 4) {t : ℝ} (ht : t ∈ Ioo (sectorBreak s j.castSucc) (sectorBreak s j.succ)) :
    interpolatedContour a R 1 t = (sliceChart a R (sectorCap j) (sectorParameter R j t)).1 := by
  let x := horizontalRadius R t
  have hx := horizontalRadius_mem R hR.le t
  have hxa := sectorWidth_switch hR hx
  have hmono := horizontalRadius_strictMono R hR
  have hanti := horizontalRadius_strictAntiOn R hR
  have hs' : horizontalRadius R (1 - s) = R * Real.cos φ :=
    (horizontalRadius_antipodal R s).trans hswitch
  have hleft : s ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self hs
  have hright : 1 - s ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨hr₀, hi₀, hr₁, hi₁⟩ := sector_ray_coordinates a x hx.1
  obtain ⟨hc₀, hd₀, hc₁, hd₁⟩ := sector_arc_coordinates a R (x / R) hR (radiusRatio_mem R hR t)
  simp only [mul_div_cancel₀ _ hR.ne'] at hc₀ hd₀ hc₁ hd₁
  obtain ⟨hp, hq⟩ := sector_endpoint_coordinates a R t
  apply Complex.ext
  · rw [hp]
    fin_cases j
    · exact hr₀.symm
    · exact hc₀.symm
    · exact hc₁.symm
    · exact hr₁.symm
  · rw [hq]
    fin_cases j
    · change t ∈ Ioo 0 s at ht
      have ht' := ht.2.trans hs.2
      have hw := hmono.monotoneOn ⟨ht.1.le, ht'.le⟩ hleft ht.2.le
      rw [hswitch] at hw
      rw [hxa.1 hw, signedWidth, ite_eq_left ht'.le]
      exact hi₀.symm
    · change t ∈ Ioo s (1 / 2) at ht
      have hw := hmono.monotoneOn hleft ⟨hs.1.le.trans ht.1.le, ht.2.le⟩ ht.1.le
      rw [hswitch] at hw
      rw [hxa.2 hw, signedWidth, ite_eq_left ht.2.le]
      exact hd₀.symm
    · change t ∈ Ioo (1 / 2) (1 - s) at ht
      have hw := hanti.antitoneOn ⟨ht.1.le, ht.2.le.trans hright.2⟩ hright ht.2.le
      rw [hs'] at hw
      rw [hxa.2 hw, signedWidth, ite_eq_right ht.1.not_ge]
      exact hd₁.symm
    · change t ∈ Ioo (1 - s) 1 at ht
      have ht' := hright.1.trans_lt ht.1
      have hw := hanti.antitoneOn hright ⟨ht'.le, ht.2.le⟩ ht.1.le
      rw [hs'] at hw
      rw [hxa.1 hw, signedWidth, ite_eq_right ht'.not_ge]
      exact hi₁.symm

private theorem hasDerivAt_sliceChart (a R t : ℝ) (cap : Bool) (ht : cap = false → t ≠ 0) :
    HasDerivAt (fun t => (sliceChart a R cap t).1) (sliceChart a R cap t).2 t := by
  cases cap
  · let φ := Real.pi / 8
    have hpos (t : ℝ) (ht : 0 < t) :
        (sliceChart a R false t).1 = (a : ℂ) + (t : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
      simp only [sliceChart, Bool.false_eq_true, ite_false, qLaplaceContour, abs_of_pos ht,
        Complex.ofReal_add, Complex.ofReal_mul, φ]
      ring
    have hneg (t : ℝ) (ht : t < 0) :
        (sliceChart a R false t).1 = (a : ℂ) + (t : ℂ) * (-(Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
      simp only [sliceChart, Bool.false_eq_true, ite_false, qLaplaceContour, abs_of_neg ht,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, φ]
      ring
    have hlinear (v : ℂ) : HasDerivAt (fun x : ℝ => (a : ℂ) + (x : ℂ) * v) v t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add (a : ℂ)
    rcases lt_or_gt_of_ne (ht rfl) with hn | hp
    · have hv : (sliceChart a R false t).2 = -(Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
        simp only [sliceChart, Bool.false_eq_true, ite_false, qLaplaceContour, ite_eq_left hn, φ]
      rw [hv]
      refine (hlinear _).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hn] with x hx
      exact hneg x hx
    · have hv : (sliceChart a R false t).2 = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
        simp only [sliceChart, Bool.false_eq_true, ite_false, qLaplaceContour, ite_eq_right hp.not_gt, φ]
      rw [hv]
      refine (hlinear _).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hp] with x hx
      exact hpos x hx
  · simp only [sliceChart, ite_true, ← circleMap_zero]
    have he : (fun x => sectorPoint a R x) = circleMap (a : ℂ) R := by
      funext x
      simp only [sectorPoint, circleMap]
    rw [he]
    exact
      hasDerivAt_circleMap (a : ℂ) R t

/-- The four substitutions at the sector endpoint of BCF `vertLines`
preserve the direction and multiply the target tangent by the scalar derivative. -/
private theorem sectorParameter_tangent (a R : ℝ) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hswitch : horizontalRadius R s = R * Real.cos φ)
    (j : Fin 4) {t : ℝ} (ht : t ∈ Ioo (sectorBreak s j.castSucc) (sectorBreak s j.succ)) :
    deriv (interpolatedContour a R 1) t =
      ((deriv (sectorParameter R j) t : ℝ) : ℂ) * (sliceChart a R (sectorCap j) (sectorParameter R j t)).2 := by
  have hu := (sectorParameter_bijOn R hR hs hswitch j).mapsTo ht
  have hne : sectorCap j = false → sectorParameter R j t ≠ 0 := by
    intro hc
    fin_cases j
    · exact (show 0 < sectorParameter R 0 t from hu.1).ne'
    · contradiction
    · contradiction
    · exact (show sectorParameter R 3 t < 0 from hu.2).ne
  have hder := (hasDerivAt_sliceChart a R _ (sectorCap j) hne).scomp t (sectorParameter_deriv R hR hs j ht).1
  rw [← Complex.real_smul]
  apply HasDerivAt.deriv
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact sectorParameter_position a R hR hs hswitch j hx

end
end
