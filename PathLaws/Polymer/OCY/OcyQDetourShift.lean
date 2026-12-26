module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceDefs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-! Segment decomposition and finite height deformation for the BCF Mellin–Barnes contour. -/

open MeasureTheory Set
open scoped Interval

namespace KPZErgodicity.GridTail

/-- Pull a finite segment back along its affine chart, retaining the signed tangent. -/
private theorem bcf_integral_affine_piece (f : ℝ → ℂ) (m b a₀ a₁ : ℝ) (hm : m ≠ 0)
    (hi : IntervalIntegrable f volume (b + m * a₀) (b + m * a₁)) :
    IntervalIntegrable (fun t => (m : ℂ) * f (b + m * t)) volume a₀ a₁ ∧
    (∫ t in a₀..a₁, (m : ℂ) * f (b + m * t)) = ∫ x in (b + m * a₀)..(b + m * a₁), f x := by
  -- Translate and rescale the interval-integrability witness along the chart.
  have ha : IntervalIntegrable (fun t => f (b + t)) volume (m * a₀) (m * a₁) :=
    by simpa only [add_sub_cancel_left] using (IntervalIntegrable.comp_add_left_iff (c := b)).mpr hi
  have hb := ha.comp_mul_left (c := m)
  rw [mul_div_cancel_left₀ _ hm, mul_div_cancel_left₀ _ hm] at hb
  refine ⟨hb.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.smul_integral_comp_add_mul f m b

/-- Pull a tail back along a translation of Lebesgue measure. -/
private theorem bcf_translate_piece (f : ℝ → ℂ) (c : ℝ) {S T : Set ℝ}
    (h : (fun t : ℝ => t + c) ⁻¹' T = S) (hi : IntegrableOn f T) :
    IntegrableOn (fun t => f (t + c)) S ∧
    (∫ t in S, f (t + c)) = ∫ x in T, f x := by
  have hEmb := (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have hVolume := measurePreserving_add_right (volume : Measure ℝ) c
  rw [← h]
  exact ⟨(hVolume.integrableOn_comp_preimage hEmb).mpr hi,
    hVolume.setIntegral_preimage_emb hEmb f T⟩

/-- BCF `445`. Decompose the five-piece Mellin–Barnes integral into its oriented segments
using the contour of `CaCsdef` and `CwPredef`. -/
theorem bcf_mellinBarnes_integral_segments (f : ℂ → ℂ) (R d : ℝ)
    (hR : 1 / 2 < R) (hd : 0 < d)
    (hlo : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Iic (-d)))
    (hhi : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Ioi d))
    (hb : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-d : ℝ) : ℂ) * Complex.I)) volume R (1 / 2))
    (hm : IntervalIntegrable (fun y : ℝ => f (1 / 2 + (y : ℂ) * Complex.I)) volume (-d) d)
    (ht : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * Complex.I)) volume (1 / 2) R) :
    let F := fun t => f (mellinBarnesLine R d t).1 * (mellinBarnesLine R d t).2
    let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
    Integrable F ∧
    (∫ t, F t) =
      Complex.I * ((∫ y in Iic (-d), V R y) + ∫ y in Ioi d, V R y) +
      (∫ x in R..(1 / 2), V x (-d)) + Complex.I * (∫ y in -d..d, V (1 / 2) y) +
      ∫ x in (1 / 2)..R, V x d := by
  intro F V
  -- Translate the real parameters on the two infinite rays.
  have helo : (fun t : ℝ => t + -d) ⁻¹' Iio (-d) = Iio 0 := by
    ext t
    change t + -d < -d ↔ t < 0
    constructor <;> intro h <;> linarith only [h]
  have hehi : (fun t : ℝ => t + (d - 3)) ⁻¹' Ici d = Ici 3 := by
    ext t
    change d ≤ t + (d - 3) ↔ 3 ≤ t
    constructor <;> intro h <;> linarith only [h]
  have hlow : Set.EqOn F (fun t => Complex.I * V R (t + -d)) (Iio 0) := by
    intro t ht₀
    have h0 : t < 0 := ht₀
    simp only [F, mellinBarnesLine, ite_eq_left h0, V, sub_eq_add_neg, mul_comm _ Complex.I]
  have hupp : Set.EqOn F (fun t => Complex.I * V R (t + (d - 3))) (Ici 3) := by
    intro t ht₃
    have h3 : 3 ≤ t := ht₃
    simp only [F, mellinBarnesLine, ite_eq_right (show ¬ t < 0 by linarith only [h3]),
      ite_eq_right (show ¬ t < 1 by linarith only [h3]), ite_eq_right (show ¬ t < 2 by linarith only [h3]),
      ite_eq_right (not_lt.mpr h3), V, mul_comm _ Complex.I, show t - 3 + d = t + (d - 3) by ring]
  have hlo' : IntegrableOn (V R) (Iio (-d)) := hlo.mono_set Iio_subset_Iic_self
  have hhi' : IntegrableOn (V R) (Ici d) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 hhi
  obtain ⟨il, el⟩ := bcf_translate_piece (fun y => Complex.I * V R y) (-d) helo (hlo'.const_mul _)
  obtain ⟨iu, eu⟩ := bcf_translate_piece (fun y => Complex.I * V R y) (d - 3) hehi (hhi'.const_mul _)
  have ilF : IntegrableOn F (Iio 0) := il.congr_fun hlow.symm measurableSet_Iio
  have iuF : IntegrableOn F (Ici 3) := iu.congr_fun hupp.symm measurableSet_Ici
  have elF : (∫ t in Iio 0, F t) = Complex.I * ∫ y in Iic (-d), V R y := by
    rw [setIntegral_congr_fun measurableSet_Iio hlow, el, integral_const_mul, integral_Iic_eq_integral_Iio]
  have euF : (∫ t in Ici 3, F t) = Complex.I * ∫ y in Ioi d, V R y := by
    rw [setIntegral_congr_fun measurableSet_Ici hupp, eu, integral_const_mul, integral_Ici_eq_integral_Ioi]
  -- Match the finite affine charts on their interiors, where the tangents are constant.
  let b := fun t : ℝ => ((1 / 2 - R : ℝ) : ℂ) * V (R + (1 / 2 - R) * t) (-d)
  let m := fun t : ℝ => Complex.I * ((2 * d : ℝ) : ℂ) * V (1 / 2) (-3 * d + (2 * d) * t)
  let u := fun t : ℝ => ((R - 1 / 2 : ℝ) : ℂ) * V (1 / 2 - 2 * (R - 1 / 2) + (R - 1 / 2) * t) d
  have eb : Set.EqOn F b (uIoo 0 1) := by
    rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro t ht'
    simp only [F, b, mellinBarnesLine, ite_eq_right (not_lt.mpr ht'.1.le), ite_eq_left ht'.2, V,
      Complex.ofReal_neg, neg_mul, sub_eq_add_neg, mul_comm _ (↑(1 / 2 + -R) : ℂ)]
  have em : Set.EqOn F m (uIoo 1 2) := by
    rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    intro t ht'
    have he : (2 * (t - 1) - 1) * d = -3 * d + (2 * d) * t := by ring
    have hx₀ : ¬ t < 0 := by have h := ht'.1; linarith only [h]
    simp only [F, m, mellinBarnesLine, ite_eq_right hx₀, ite_eq_right (not_lt.mpr ht'.1.le),
      ite_eq_left ht'.2, V, he, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have et : Set.EqOn F u (uIoo 2 3) := by
    rw [uIoo_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    intro t ht'
    have he : 1 / 2 + (R - 1 / 2) * (t - 2) = 1 / 2 - 2 * (R - 1 / 2) + (R - 1 / 2) * t := by ring
    have hx₀ : ¬ t < 0 := by have h := ht'.1; linarith only [h]
    have hx₁ : ¬ t < 1 := by have h := ht'.1; linarith only [h]
    simp only [F, u, mellinBarnesLine, ite_eq_right hx₀, ite_eq_right hx₁,
      ite_eq_right (not_lt.mpr ht'.1.le), ite_eq_left ht'.2, V]
    rw [← he, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      mul_comm]
  -- Evaluate the affine substitutions at the oriented endpoints of each segment.
  have hbA : IntervalIntegrable b volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, b t) = ∫ x in R..(1 / 2), V x (-d) := by
    have he : R + (1 / 2 - R) * 1 = 1 / 2 := by ring
    have hh := bcf_integral_affine_piece (fun x => V x (-d)) (1 / 2 - R) R 0 1
      (sub_ne_zero.mpr hR.ne) (by simpa only [mul_zero, add_zero, he] using hb)
    simpa only [b, mul_zero, add_zero, he] using hh
  have hmA : IntervalIntegrable m volume 1 2 ∧
      (∫ t in (1 : ℝ)..2, m t) = Complex.I * ∫ y in -d..d, V (1 / 2) y := by
    have he₁ : -3 * d + (2 * d) * 1 = -d := by ring
    have he₂ : -3 * d + (2 * d) * 2 = d := by ring
    have hmv : IntervalIntegrable (V (1 / 2)) volume (-d) d := by
      simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hm
    obtain ⟨hmi, hme⟩ := bcf_integral_affine_piece (V (1 / 2)) (2 * d) (-3 * d) 1 2 (by positivity)
      (by simpa only [he₁, he₂] using hmv)
    simp only [he₁, he₂] at hme
    refine ⟨?_, ?_⟩
    · simpa only [m, mul_assoc Complex.I] using hmi.const_mul Complex.I
    · simp only [m, mul_assoc Complex.I, intervalIntegral.integral_const_mul] at ⊢ hme
      rw [hme]
  have htA : IntervalIntegrable u volume 2 3 ∧
      (∫ t in (2 : ℝ)..3, u t) = ∫ x in (1 / 2)..R, V x d := by
    have he₁ : 1 / 2 - 2 * (R - 1 / 2) + (R - 1 / 2) * 2 = 1 / 2 := by ring
    have he₂ : 1 / 2 - 2 * (R - 1 / 2) + (R - 1 / 2) * 3 = R := by ring
    have hh := bcf_integral_affine_piece (fun x => V x d) (R - 1 / 2) (1 / 2 - 2 * (R - 1 / 2)) 2 3
      (sub_ne_zero.mpr hR.ne') (by simpa only [he₁, he₂] using ht)
    simpa only [u, he₁, he₂] using hh
  have ib := hbA.1.congr_uIoo eb.symm
  have im := hmA.1.congr_uIoo em.symm
  have it := htA.1.congr_uIoo et.symm
  -- Join the three finite pieces, then attach the two integrable tails.
  have hc := (ib.trans im).trans it
  have ic := (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0 : ℝ) ≤ 3)).mp hc
  have ir : IntegrableOn F (Ici 0) := by
    rw [← Ico_union_Ici_eq_Ici (show (0 : ℝ) ≤ 3 by norm_num)]
    exact ic.union iuF
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact ilF.union ir
  -- Sum the pieces after dropping the Lebesgue-null endpoints.
  have hDisjoint : Disjoint (Ico (0 : ℝ) 3) (Ici 3) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy) hx.2
  rw [← intervalIntegral.integral_Iio_add_Ici ilF ir,
    ← Ico_union_Ici_eq_Ici (show (0 : ℝ) ≤ 3 by norm_num),
    setIntegral_union hDisjoint measurableSet_Ici ic iuF,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    ← intervalIntegral.integral_add_adjacent_intervals (ib.trans im) it,
    ← intervalIntegral.integral_add_adjacent_intervals ib im, elF, euF,
    intervalIntegral.integral_congr_uIoo eb, intervalIntegral.integral_congr_uIoo em,
    intervalIntegral.integral_congr_uIoo et, hbA.2, hmA.2, htA.2, mul_add]
  abel

/-- BCF `finiteSprop`, with the Astra replacement derivation. Move the finite detour
by applying Cauchy–Goursat on the upper and lower bands and including the adjacent tails. -/
theorem bcf_mellinBarnes_shift_height (f : ℂ → ℂ) (R d₁ d₂ : ℝ)
    (hR : 1 / 2 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hneg : DifferentiableOn ℂ f (Icc (1 / 2) R ×ℂ uIcc (-d₁) (-d₂)))
    (hpos : DifferentiableOn ℂ f (Icc (1 / 2) R ×ℂ uIcc d₁ d₂))
    (hl₁ : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Iic (-d₁)))
    (hl₂ : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Iic (-d₂)))
    (hu₁ : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Ioi d₁))
    (hu₂ : IntegrableOn (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) (Ioi d₂))
    (hm₁ : IntervalIntegrable (fun y : ℝ => f (1 / 2 + (y : ℂ) * Complex.I)) volume (-d₁) d₁)
    (hm₂ : IntervalIntegrable (fun y : ℝ => f (1 / 2 + (y : ℂ) * Complex.I)) volume (-d₂) d₂) :
    let F := fun d t => f (mellinBarnesLine R d t).1 * (mellinBarnesLine R d t).2
    Integrable (F d₁) ∧ Integrable (F d₂) ∧ (∫ t, F d₁ t) = ∫ t, F d₂ t := by
  intro F
  let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
  -- Identify the horizontal and vertical charts on a closed rectangle.
  have hv (x y : ℝ) :
      ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧
      ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
    simp [Complex.mul_re, Complex.mul_im]
  -- Continuity of the integrand along each edge gives its interval integrability.
  have hHorizontal {a b y : ℝ} (h : DifferentiableOn ℂ f (Icc (1 / 2) R ×ℂ uIcc a b))
      (hy : y ∈ uIcc a b) : IntervalIntegrable (fun x => V x y) volume (1 / 2) R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR.le
    apply h.continuousOn.comp (by fun_prop)
    intro x hx
    change (↑x + ↑y * Complex.I : ℂ).re ∈ Icc (1 / 2) R ∧
      (↑x + ↑y * Complex.I : ℂ).im ∈ uIcc a b
    rw [(hv x y).1, (hv x y).2]
    exact ⟨hx, hy⟩
  have hVertical {a b x : ℝ} (h : DifferentiableOn ℂ f (Icc (1 / 2) R ×ℂ uIcc a b))
      (hx : x ∈ Icc (1 / 2) R) : IntervalIntegrable (V x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply h.continuousOn.comp (by fun_prop)
    intro y hy
    change (↑x + ↑y * Complex.I : ℂ).re ∈ Icc (1 / 2) R ∧
      (↑x + ↑y * Complex.I : ℂ).im ∈ uIcc a b
    rw [(hv x y).1, (hv x y).2]
    exact ⟨hx, hy⟩
  -- Cauchy–Goursat equates the two paths around each finite band.
  have hrect {a b : ℝ} (h : DifferentiableOn ℂ f (Icc (1 / 2) R ×ℂ uIcc a b)) :
      IntervalIntegrable (fun x => V x a) volume (1 / 2) R ∧
      IntervalIntegrable (fun x => V x b) volume (1 / 2) R ∧
      IntervalIntegrable (V R) volume a b ∧ IntervalIntegrable (V (1 / 2)) volume a b ∧
      (∫ x in (1 / 2 : ℝ)..R, V x a) - (∫ x in (1 / 2 : ℝ)..R, V x b) +
        Complex.I * (∫ y in a..b, V R y) - Complex.I * (∫ y in a..b, V (1 / 2) y) = 0 := by
    refine ⟨hHorizontal h left_mem_uIcc, hHorizontal h right_mem_uIcc,
      hVertical h (right_mem_Icc.mpr hR.le), hVertical h (left_mem_Icc.mpr hR.le), ?_⟩
    have hz : DifferentiableOn ℂ f (uIcc (1 / 2) R ×ℂ uIcc a b) := by rwa [uIcc_of_le hR.le]
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (⟨1 / 2, a⟩ : ℂ) (⟨R, b⟩ : ℂ) hz
    simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul] using hC
  obtain ⟨hTop₁, hTop₂, _, _, hUpperRect⟩ := hrect hpos
  obtain ⟨hBottom₁, hBottom₂, _, hLeftLower, hLowerRect⟩ := hrect hneg
  -- Decompose each full contour with the horizontal integrability just obtained.
  obtain ⟨hi₁, he₁⟩ :=
    bcf_mellinBarnes_integral_segments f R d₁ hR hd₁ hl₁ hu₁ hBottom₁.symm hm₁ hTop₁
  obtain ⟨hi₂, he₂⟩ :=
    bcf_mellinBarnes_integral_segments f R d₂ hR hd₂ hl₂ hu₂ hBottom₂.symm hm₂ hTop₂
  refine ⟨hi₁, hi₂, ?_⟩
  -- Express the differences of the central segment and tails by the vertical edges.
  rw [he₁, he₂]
  have hmid₁ : IntervalIntegrable (V (1 / 2)) volume (-d₁) d₁ := by
    simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hm₁
  have hmid₂ : IntervalIntegrable (V (1 / 2)) volume (-d₂) d₂ := by
    simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hm₂
  have hmid := intervalIntegral.integral_interval_sub_interval_comm hmid₁ hmid₂ hLeftLower
  have hl := intervalIntegral.integral_Iic_sub_Iic hl₁ hl₂
  have hu := intervalIntegral.integral_Ioi_sub_Ioi' hu₁ hu₂
  have e₁ := intervalIntegral.integral_symm (μ := volume) (f := fun x => V x (-d₁)) (1 / 2) R
  have e₂ := intervalIntegral.integral_symm (μ := volume) (f := fun x => V x (-d₂)) (1 / 2) R
  -- Reverse the lower horizontal edges and cancel the two closed rectangle integrals.
  simp only [V] at hUpperRect hLowerRect hmid e₁ e₂
  rw [e₁, e₂]
  linear_combination hUpperRect - hLowerRect + Complex.I * (hmid - hl + hu)

end KPZErgodicity.GridTail
