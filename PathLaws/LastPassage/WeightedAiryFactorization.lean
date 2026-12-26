module

public import PathLaws.LastPassage.WeightedAiryFactorizationDefs
public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.LastPassage.AiryOneTimeGram
public import PathLaws.LastPassage.WeightedAiryFactorizationAux
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set
open PathLaws.Polymer.OCY

noncomputable section

private theorem measurable_airy_mellin (α : PositiveTime) (b : ℝ) :
    Measurable (fun p : ℝ × ℝ => airyMellinFactor α b p.1 p.2) := by
  unfold airyMellinFactor
  fun_prop

private theorem contour_factor_phase (c r w z : ℝ) :
    let w₁ := ((-c : ℝ) : ℂ) + (w : ℂ) * Complex.I
    let z₁ := (c : ℂ) + (z : ℂ) * Complex.I
    Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r : ℂ) * z₁) =
      PathLaws.airyVertical 0 c (-w) * PathLaws.airyVertical r c z := by
  dsimp [PathLaws.airyVertical, PathLaws.airyEntire]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_airy_contour_factor_integrand_le (α : PositiveTime) (b w : ℝ)
    (r : AiryHalfLine) (z : ℝ) :
    let c := α.1 / 4
    let M := α.1⁻¹ * Real.pi * Real.exp (-α.1 * b / 2) * Real.exp (2 * c ^ 3 / 3) /
      (2 * Real.pi)
    ‖airyContourFactorIntegrand α b w r z‖ ≤
      M * Real.exp (-c * w ^ 2) * Real.exp (-c * r.1) * Real.exp (-c * z ^ 2) := by
  let c := α.1 / 4
  let M := α.1⁻¹ * Real.pi * Real.exp (-α.1 * b / 2)
  have hπ : 0 < 2 * Real.pi := by positivity
  -- Separate the cubic phase into the two Airy Gaussians.
  unfold airyContourFactorIntegrand
  dsimp only
  rw [show -α.1 / 4 = -c by dsimp [c]; ring, contour_factor_phase, norm_div, norm_mul,
    norm_neg, norm_mul, PathLaws.norm_airyVertical, PathLaws.norm_airyVertical,
    neg_sq, zero_mul, sub_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg hπ.le]
  calc
    _ ≤ M * (Real.exp (c ^ 3 / 3 - c * w ^ 2) *
        Real.exp (c ^ 3 / 3 - r.1 * c - c * z ^ 2)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_airy_mellin_le α b w z) (by positivity)) hπ.le
    _ = _ := by
      change _ = M * Real.exp (2 * c ^ 3 / 3) / (2 * Real.pi) *
        Real.exp (-c * w ^ 2) * Real.exp (-c * r.1) * Real.exp (-c * z ^ 2)
      rw [show c ^ 3 / 3 - c * w ^ 2 = c ^ 3 / 3 + -(c * w ^ 2) by ring,
        show c ^ 3 / 3 - r.1 * c - c * z ^ 2 =
          c ^ 3 / 3 + -c * r.1 + -(c * z ^ 2) by ring,
        show 2 * c ^ 3 / 3 = c ^ 3 / 3 + c ^ 3 / 3 by ring]
      simp only [Real.exp_add, neg_mul]
      ring

private theorem measurable_airy_contour_factor_integrand (α : PositiveTime) (b : ℝ) :
    Measurable (fun p : (ℝ × AiryHalfLine) × ℝ =>
      airyContourFactorIntegrand α b p.1.1 p.1.2 p.2) := by
  let P := (ℝ × AiryHalfLine) × ℝ
  have hm := (measurable_airy_mellin α b).comp (show
    Measurable (fun p : P => (p.1.1, p.2)) from
      (measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable (fun p : P => (-α.1 / 4 : ℝ) + (p.1.1 : ℂ) * Complex.I) :=
    measurable_const.add
      ((Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_fst)).mul_const _)
  have hz : Measurable (fun p : P => (α.1 / 4 : ℝ) + (p.2 : ℂ) * Complex.I) :=
    measurable_const.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _)
  have hr : Measurable (fun p : P => (p.1.2.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  exact (hm.neg.mul (Complex.continuous_exp.measurable.comp
    ((((hz.pow_const 3).sub (hw.pow_const 3)).div_const 3).sub (hr.mul hz)))).div_const _

/-- Integrating the inner Gaussian gives a separable envelope for the factor
`A` in BCF `PFLemKPZreformuation`. The envelope retains decay in both variables. -/
private theorem airy_contour_factor_bound (α : PositiveTime) (b : ℝ) :
    ∃ (h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r)) (C : ℝ),
      0 ≤ C ∧ ∀ w r, ‖airyContourFactor α b h w r‖ ≤
        C * Real.exp (-(α.1 / 4) * w ^ 2) * Real.exp (-(α.1 / 4) * r.1) := by
  let c := α.1 / 4
  have ha : 0 < α.1 := α.2
  have hc : 0 < c := by positivity
  let M := α.1⁻¹ * Real.pi * Real.exp (-α.1 * b / 2) * Real.exp (2 * c ^ 3 / 3) /
    (2 * Real.pi)
  let G : ℝ → ℝ := fun z => Real.exp (-c * z ^ 2)
  have hG : Integrable G := integrable_exp_neg_mul_sq hc
  have h (w : ℝ) (r : AiryHalfLine) : Integrable (airyContourFactorIntegrand α b w r) := by
    have hm := (measurable_airy_contour_factor_integrand α b).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ => ((w, r), z)))
    exact (hG.const_mul (M * G w * Real.exp (-c * r.1))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun z => norm_airy_contour_factor_integrand_le α b w r z)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨h, M * ∫ z : ℝ, G z, mul_nonneg hM (integral_nonneg fun _ => Real.exp_nonneg _), ?_⟩
  intro w r
  calc
    _ ≤ ∫ z : ℝ, ‖airyContourFactorIntegrand α b w r z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, (M * G w * Real.exp (-c * r.1)) * G z :=
      integral_mono (h w r).norm (hG.const_mul _) (norm_airy_contour_factor_integrand_le α b w r)
    _ = _ := by rw [integral_const_mul]; dsimp only [G]; ring

private theorem integrable_airy_half_line {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Ici 0)) :
    Integrable (fun r : AiryHalfLine => f r.1) airyHalfLineVolume :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ici).mp hf

private theorem integrable_airy_half_line_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun r : AiryHalfLine => Real.exp (-c * r.1)) airyHalfLineVolume :=
  integrable_airy_half_line
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0))

private theorem norm_airy_contour_dual_factor (α : PositiveTime) (r : AiryHalfLine) (w : ℝ) :
    ‖airyContourDualFactor α r w‖ = Real.exp (-(α.1 / 4) * r.1) / (2 * Real.pi) := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  unfold airyContourDualFactor
  rw [norm_div, Complex.norm_exp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg hπ]
  congr 2
  simp [Complex.mul_re, Complex.add_re]
  ring

private theorem measurable_airy_contour_dual_factor (α : PositiveTime) :
    Measurable (fun p : AiryHalfLine × ℝ => airyContourDualFactor α p.1 p.2) := by
  unfold airyContourDualFactor
  fun_prop

/-- The Gaussian and exponential envelopes give entry and determinant-product
integrability and a row bound for the first exchange in BCF `PFLemKPZreformuation`. -/
private theorem airy_contour_factor_products_integrable (α : PositiveTime) (b : ℝ) :
    ∃ h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r),
      let A := airyContourFactor α b h
      let B := airyContourDualFactor α
      Measurable (fun p : ℝ × AiryHalfLine => A p.1 p.2) ∧
      Measurable (fun p : AiryHalfLine × ℝ => B p.1 p.2) ∧
      (∀ w w', Integrable (fun r => A w r * B r w') airyHalfLineVolume) ∧
      (∀ r r', Integrable (fun w => B r w * A w r')) ∧
      (∀ m, Integrable (fredholmFactorProduct A B m)
        ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => airyHalfLineVolume))) ∧
      let K := fun w w' => ∫ r, A w r * B r w' ∂airyHalfLineVolume
      ∃ g : ℝ → ℝ, Measurable (fun p : ℝ × ℝ => K p.1 p.2) ∧ Integrable g ∧
        ∀ w w', ‖K w w'‖ ≤ g w := by
  obtain ⟨h, C, hC, hbound⟩ := airy_contour_factor_bound α b
  let c := α.1 / 4
  have hα : 0 < α.1 := α.2
  have hc : 0 < c := by positivity
  -- Measurability of the contour factor follows by parameter integration.
  have hA : Measurable (fun p : ℝ × AiryHalfLine => airyContourFactor α b h p.1 p.2) :=
    (measurable_airy_contour_factor_integrand α b).stronglyMeasurable.integral_prod_right'.measurable
  have hB := measurable_airy_contour_dual_factor α
  let a : ℝ → ℝ := fun w => C * Real.exp (-c * w ^ 2)
  let q : AiryHalfLine → ℝ := fun r => Real.exp (-c * r.1)
  let D := (2 * Real.pi)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : Integrable (fun w => a w * D) := (integrable_exp_neg_mul_sq hc).const_mul C |>.mul_const D
  have hq : Integrable (fun r => q r * q r) airyHalfLineVolume := by
    simp only [q, ← Real.exp_add]
    simpa only [show ∀ x : ℝ, -c * x + -c * x = -(2 * c) * x from fun x => by ring]
      using integrable_airy_half_line_exp (show 0 < 2 * c by positivity)
  have hBn (r : AiryHalfLine) (w : ℝ) : ‖airyContourDualFactor α r w‖ ≤ q r * D := by
    rw [norm_airy_contour_dual_factor, div_eq_mul_inv]
  obtain ⟨hAB, hBA, hprod⟩ := airy_factor_product_integrable volume airyHalfLineVolume
    (airyContourFactor α b h) (airyContourDualFactor α) hA hB a (fun _ => D) q q
    (fun _ => mul_nonneg hC (Real.exp_nonneg _)) (fun _ => hD)
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) ha hq hbound hBn
  -- Integration in the half-line variable leaves the Gaussian row envelope.
  refine ⟨h, hA, hB, hAB, hBA, hprod, _, airy_factor_composition_row_bound volume airyHalfLineVolume
    (airyContourFactor α b h) (airyContourDualFactor α) hA hB hAB _ _ ha hq ?_⟩
  intro w w' r
  rw [norm_mul]
  calc
    _ ≤ (a w * q r) * (q r * D) := mul_le_mul (hbound w r) (hBn r w') (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_nonneg _))
    _ = _ := by ring

/-- The contour factors in BCF `PFLemKPZreformuation` have measurable entries
and integrable entry and determinant products. -/
theorem airy_contour_factor_integrability (α : PositiveTime) (b : ℝ) :
    ∃ h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r),
      let A := airyContourFactor α b h
      let B := airyContourDualFactor α
      Measurable (fun p : ℝ × AiryHalfLine => A p.1 p.2) ∧
      Measurable (fun p : AiryHalfLine × ℝ => B p.1 p.2) ∧
      (∀ w w', Integrable (fun r => A w r * B r w') airyHalfLineVolume) ∧
      (∀ r r', Integrable (fun w => B r w * A w r')) ∧
      ∀ m, Integrable (fredholmFactorProduct A B m)
        ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => airyHalfLineVolume)) := by
  obtain ⟨h, hA, hB, hAB, hBA, hprod, _⟩ := airy_contour_factor_products_integrable α b
  exact ⟨h, hA, hB, hAB, hBA, hprod⟩

private def contourFactorProduct (α : PositiveTime) (b w w' : ℝ)
    (p : ℝ × AiryHalfLine) : ℂ :=
  airyContourFactorIntegrand α b w p.2 p.1 * airyContourDualFactor α p.2 w'

private theorem integrable_contour_factor_product (α : PositiveTime) (b w w' : ℝ) :
    Integrable (contourFactorProduct α b w w') (volume.prod airyHalfLineVolume) := by
  let c := α.1 / 4
  have hα : 0 < α.1 := α.2
  have hc : 0 < c := by positivity
  -- The normalized product is bounded by a Gaussian times a half-line exponential.
  have hmA := (measurable_airy_contour_factor_integrand α b).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst :
        Measurable (fun p : ℝ × AiryHalfLine => ((w, p.2), p.1)))
  have hmB := (measurable_airy_contour_dual_factor α).comp
      (measurable_snd.prodMk measurable_const :
        Measurable (fun p : ℝ × AiryHalfLine => (p.2, w')))
  let M := α.1⁻¹ * Real.pi * Real.exp (-α.1 * b / 2) * Real.exp (2 * c ^ 3 / 3) /
    (2 * Real.pi)
  let g : ℝ → ℝ := fun z => M * Real.exp (-c * w ^ 2) * Real.exp (-c * z ^ 2)
  let q : AiryHalfLine → ℝ := fun r => Real.exp (-(2 * c) * r.1) / (2 * Real.pi)
  have hg : Integrable g := (integrable_exp_neg_mul_sq hc).const_mul _
  have hq : Integrable q airyHalfLineVolume :=
    (integrable_airy_half_line_exp (show 0 < 2 * c by positivity)).div_const _
  have hbound (z : ℝ) (r : AiryHalfLine) : ‖contourFactorProduct α b w w' (z, r)‖ ≤
      g z * q r := by
    have hr := norm_airy_contour_dual_factor α r w'
    unfold contourFactorProduct
    rw [norm_mul, hr]
    have hn : 0 ≤ Real.exp (-c * r.1) / (2 * Real.pi) := by positivity
    have hA : ‖airyContourFactorIntegrand α b w r z‖ ≤
        M * Real.exp (-c * w ^ 2) * Real.exp (-c * r.1) * Real.exp (-c * z ^ 2) :=
      norm_airy_contour_factor_integrand_le α b w r z
    refine (mul_le_mul_of_nonneg_right hA hn).trans_eq ?_
    change _ = (M * Real.exp (-c * w ^ 2) * Real.exp (-c * z ^ 2)) *
      (Real.exp (-(2 * c) * r.1) / (2 * Real.pi))
    rw [show -(2 * c) * r.1 = -c * r.1 + -c * r.1 by ring, Real.exp_add]
    ring
  have hMeas : Measurable (contourFactorProduct α b w w') := by
    change Measurable ((fun p : ℝ × AiryHalfLine => airyContourFactorIntegrand α b w p.2 p.1) *
      (fun p : ℝ × AiryHalfLine => airyContourDualFactor α p.2 w'))
    exact hmA.mul hmB
  have hInt : Integrable (fun p : ℝ × AiryHalfLine => g p.1 * q p.2)
      (volume.prod airyHalfLineVolume) := hg.mul_prod hq
  exact hInt.mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun p => hbound p.1 p.2)

private theorem integral_contour_factor_product_half_line (α : PositiveTime) (b w w' z : ℝ) :
    Integrable (fun r => contourFactorProduct α b w w' (z, r)) airyHalfLineVolume ∧
    (∫ r, contourFactorProduct α b w w' (z, r) ∂airyHalfLineVolume) =
      airyCdrpContourIntegrand α b w w' z := by
  have hα : 0 < α.1 := α.2
  let z₁ : ℂ := (α.1 / 4 : ℝ) + (z : ℂ) * Complex.I
  let w₁ : ℂ := (-α.1 / 4 : ℝ) + (w : ℂ) * Complex.I
  let w₂ : ℂ := (-α.1 / 4 : ℝ) + (w' : ℂ) * Complex.I
  let u := z₁ - w₂
  have hu : 0 < u.re := by
    dsimp [u, z₁, w₂]
    simp [Complex.mul_re]
    linarith
  let H := (-airyMellinFactor α b w z) * Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3) /
    (2 * Real.pi) ^ 2
  have hsplit (r : AiryHalfLine) :
      contourFactorProduct α b w w' (z, r) = H * Complex.exp (-u * (r.1 : ℂ)) := by
    change (-airyMellinFactor α b w z) *
      Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r.1 : ℂ) * z₁) / (2 * Real.pi) *
      (Complex.exp ((r.1 : ℂ) * w₂) / (2 * Real.pi)) = _
    have he : (z₁ ^ 3 - w₁ ^ 3) / 3 - (r.1 : ℂ) * z₁ =
        (z₁ ^ 3 - w₁ ^ 3) / 3 + -((r.1 : ℂ) * z₁) := sub_eq_add_neg _ _
    rw [he, Complex.exp_add, show -u * (r.1 : ℂ) =
      -((r.1 : ℂ) * z₁) + (r.1 : ℂ) * w₂ by dsimp [u]; ring, Complex.exp_add]
    dsimp only [H]
    ring
  have hL := airy_laplace_integral_half_line u hu
  simp_rw [hsplit]
  refine ⟨(integrable_airy_half_line hL.1).const_mul H, ?_⟩
  rw [integral_const_mul, airyHalfLineVolume,
    integral_subtype_comap measurableSet_Ici (fun r : ℝ => Complex.exp (-u * r)), hL.2]
  change H * u⁻¹ = (-airyMellinFactor α b w z) * Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3) /
    u / (2 * Real.pi) ^ 2
  dsimp only [H]
  ring

/-- The Laplace representation of `1 / (z - w')` identifies the contour
kernel with `AB` in BCF `PFLemKPZreformuation`. Both entry integrals converge. -/
private theorem airy_contour_factor_AB (α : PositiveTime) (b : ℝ)
    (h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r)) (w w' : ℝ) :
    Integrable (airyCdrpContourIntegrand α b w w') ∧
    Integrable (fun r => airyContourFactor α b h w r * airyContourDualFactor α r w')
      airyHalfLineVolume ∧
    (∫ z, airyCdrpContourIntegrand α b w w' z) =
      ∫ r, airyContourFactor α b h w r * airyContourDualFactor α r w' ∂airyHalfLineVolume := by
  have hF := integrable_contour_factor_product α b w w'
  have hz (z : ℝ) := (integral_contour_factor_product_half_line α b w w' z).2
  -- In the opposite order the inner integral is the displayed factor A.
  have hr (r : AiryHalfLine) : (∫ z, contourFactorProduct α b w w' (z, r)) =
      airyContourFactor α b h w r * airyContourDualFactor α r w' :=
    integral_mul_const (airyContourDualFactor α r w') _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hz] using hF.integral_prod_left
  · simpa only [hr] using hF.integral_prod_right
  · calc
      _ = ∫ z : ℝ, ∫ r : AiryHalfLine, contourFactorProduct α b w w' (z, r)
            ∂airyHalfLineVolume := integral_congr_ae (Eventually.of_forall fun z => (hz z).symm)
      _ = ∫ r : AiryHalfLine, (∫ z : ℝ, contourFactorProduct α b w w' (z, r))
            ∂airyHalfLineVolume :=
        integral_integral_swap (f := fun z r => contourFactorProduct α b w w' (z, r)) hF
      _ = _ := integral_congr_ae (Eventually.of_forall hr)

private theorem airy_mellin_fubini_entry (α : PositiveTime) (b w z : ℝ) (r r' : AiryHalfLine) :
    let c := α.1 / 4
    let f := fun x : ℝ =>
      -(((1 + Real.exp (α.1 * (b - x)))⁻¹ : ℝ) : ℂ) *
        (PathLaws.airyVertical (x + r.1) c (-w) * PathLaws.airyVertical (x + r'.1) c z) /
        (2 * Real.pi) ^ 2
    Integrable f ∧
    (∫ x : ℝ, f x) =
      airyContourDualFactor α r w * airyContourFactorIntegrand α b w r' z := by
  intro c f
  let z₁ : ℂ := (c : ℂ) + (z : ℂ) * Complex.I
  let w₁ : ℂ := ((-c : ℝ) : ℂ) + (w : ℂ) * Complex.I
  let u : ℂ := (α.1 / 2 : ℝ) + (z - w : ℝ) * Complex.I
  let t : ℝ → ℝ := fun x => (1 + Real.exp (α.1 * (b - x)))⁻¹
  let D := -Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r'.1 : ℂ) * z₁ + (r.1 : ℂ) * w₁) /
    (2 * Real.pi) ^ 2
  have hu : u = z₁ - w₁ := by dsimp [u, z₁, w₁, c]; push_cast; ring
  have hphase (x : ℝ) :
      PathLaws.airyVertical (x + r.1) c (-w) * PathLaws.airyVertical (x + r'.1) c z =
        Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r'.1 : ℂ) * z₁ + (r.1 : ℂ) * w₁) *
          Complex.exp (-u * (x : ℂ)) := by
    simp only [PathLaws.airyVertical, PathLaws.airyEntire, ← Complex.exp_add]
    congr 1
    rw [hu]
    dsimp only [z₁, w₁]
    push_cast
    ring
  have he (x : ℝ) : f x = D * ((t x : ℂ) * Complex.exp (-u * (x : ℂ))) := by
    dsimp only [f, t, D]
    rw [hphase]
    ring
  have hM := airy_mellin_factor_eq_integral α b w z
  refine ⟨(hM.1.const_mul D).congr (Eventually.of_forall fun x => (he x).symm), ?_⟩
  have heI : (∫ x : ℝ, f x) = D * airyMellinFactor α b w z := by
    calc
      _ = ∫ x : ℝ, D * ((t x : ℂ) * Complex.exp (-u * (x : ℂ))) :=
        integral_congr_ae (Eventually.of_forall he)
      _ = _ := by rw [integral_const_mul, hM.2]
  rw [heI]
  have hw : (-α.1 / 4 : ℝ) = -c := by dsimp [c]; ring
  simp only [airyContourDualFactor, airyContourFactorIntegrand, hw]
  change D * airyMellinFactor α b w z =
    (Complex.exp ((r.1 : ℂ) * w₁) / (2 * Real.pi)) *
      ((-airyMellinFactor α b w z) *
        Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r'.1 : ℂ) * z₁) / (2 * Real.pi))
  simp only [D, Complex.exp_add]
  ring

/-- The reversed contour factors give the negative of the half-line kernel
in BCF `PFLemKPZreformuation` and `PFeqKPZ`. Both entry integrals converge. -/
private theorem airy_contour_factor_BA (α : PositiveTime) (b : ℝ)
    (h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r)) (r r' : AiryHalfLine) :
    Integrable (fun w => airyContourDualFactor α r w * airyContourFactor α b h w r') ∧
    Integrable (airyHalfLineIntegrand α b r r') ∧
    (∫ w, airyContourDualFactor α r w * airyContourFactor α b h w r') =
      -(∫ x, airyHalfLineIntegrand α b r r' x) := by
  let c := α.1 / 4
  let F := fun p : (ℝ × ℝ) × ℝ =>
    -(((1 + Real.exp (α.1 * (b - p.2)))⁻¹ : ℝ) : ℂ) *
      (PathLaws.airyVertical (p.2 + r.1) c (-p.1.1) *
        PathLaws.airyVertical (p.2 + r'.1) c p.1.2) / (2 * Real.pi) ^ 2
  -- Both directions of Fubini use the same joint integrability certificate.
  obtain ⟨hF, hprofile⟩ := airy_fermi_contour_integrals α.1 b r.1 r'.1 α.2
  have hFi : Integrable F ((volume.prod volume).prod volume) := hF
  have hprofile' (x : ℝ) : -(∫ p : ℝ × ℝ, F (p, x) ∂(volume.prod volume)) =
      airyHalfLineIntegrand α b r r' x := by
    rw [(hprofile x).2, Complex.ofReal_neg, neg_neg]
    rfl
  have hM (p : ℝ × ℝ) : (∫ x : ℝ, F (p, x)) =
      airyContourDualFactor α r p.1 * airyContourFactorIntegrand α b p.1 r' p.2 :=
    (airy_mellin_fubini_entry α b p.1 p.2 r r').2
  let H := fun p : ℝ × ℝ => ∫ x : ℝ, F (p, x)
  have hH : Integrable H (volume.prod volume) := hFi.integral_prod_left
  have hentry (w : ℝ) : (∫ z : ℝ, H (w, z)) =
      airyContourDualFactor α r w * airyContourFactor α b h w r' := by
    simp_rw [H, hM]
    exact integral_const_mul _ _
  refine ⟨hH.integral_prod_left.congr (Eventually.of_forall hentry),
    hFi.integral_prod_right.neg.congr (Eventually.of_forall hprofile'), ?_⟩
  calc
    _ = ∫ w : ℝ, ∫ z : ℝ, H (w, z) := integral_congr_ae (Eventually.of_forall fun w => (hentry w).symm)
    _ = ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) := (integral_prod H hH).symm
    _ = ∫ x : ℝ, (∫ p : ℝ × ℝ, F (p, x) ∂(volume.prod volume)) :=
      integral_integral_swap (f := fun p x => F (p, x)) hFi
    _ = _ := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => (neg_eq_iff_eq_neg.mp (hprofile' x)))

/-- The weighted factors from BCF `PFeqKPZ` have integrable entry and
determinant products for the exchange using `PathLaws.physical_airy_one_time_gram`. -/
theorem airy_weighted_factor_integrability (α : PositiveTime) (b : ℝ) :
    let A := weightedAiryFactor α b
    let B := fun r x => -A x r
    Measurable (fun p : ℝ × AiryHalfLine => A p.1 p.2) ∧
    Measurable (fun p : AiryHalfLine × ℝ => B p.1 p.2) ∧
    (∀ x y, Integrable (fun r => A x r * B r y) airyHalfLineVolume) ∧
    (∀ r r', Integrable (fun x => B r x * A x r')) ∧
    ∀ m, Integrable (fredholmFactorProduct A B m)
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (Measure.pi fun _ => airyHalfLineVolume)) := by
  let c := α.1 / 4
  have hα : 0 < α.1 := α.2
  let A := weightedAiryFactor α b
  let B := fun r x => -A x r
  have hprofile : Continuous PathLaws.physicalAiryProfile := PathLaws.continuous_airyContour.2
  have hA : Measurable (fun p : ℝ × AiryHalfLine => A p.1 p.2) := by
    dsimp [A, weightedAiryFactor, airyFermiWeight]
    fun_prop
  have hB : Measurable (fun p : AiryHalfLine × ℝ => B p.1 p.2) :=
    (hA.comp measurable_swap).neg
  -- Shift the Airy profiles and balance their growth with the Fermi weight.
  obtain ⟨C, hC, hbound⟩ := airy_weighted_profile_bound α.1 b hα
  let a := fun x : ℝ => C * Real.exp (-c * |x|)
  let q := fun r : AiryHalfLine => Real.exp (-c * r.1)
  have ha : Integrable (fun x => a x * a x) := by
    have h := (airy_fermi_sqrt_decay (2 * α.1) b (by positivity)).1.const_mul (C * C)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only [a]
    rw [show -(2 * α.1 / 4) * |x| = -c * |x| + -c * |x| by dsimp [c]; ring, Real.exp_add]
    ring
  have hq : Integrable (fun r => q r * q r) airyHalfLineVolume := by
    simp only [q, ← Real.exp_add]
    simpa only [show ∀ x : ℝ, -c * x + -c * x = -(2 * c) * x from fun x => by ring]
      using integrable_airy_half_line_exp (show 0 < 2 * c by positivity)
  have hAn (x : ℝ) (r : AiryHalfLine) : ‖A x r‖ ≤ a x * q r := by
    simpa only [A, weightedAiryFactor, airyFermiWeight, Complex.norm_real, Real.norm_eq_abs]
      using hbound x r.1
  refine ⟨hA, hB, airy_factor_product_integrable volume airyHalfLineVolume
    A B hA hB a a q q (fun _ => mul_nonneg hC (Real.exp_nonneg _))
    (fun _ => mul_nonneg hC (Real.exp_nonneg _)) (fun _ => Real.exp_nonneg _)
    (fun _ => Real.exp_nonneg _) ha hq hAn ?_⟩
  intro r x
  rw [show B r x = -A x r from rfl, norm_neg, mul_comm]
  exact hAn x r

/-- The second factor exchange identifies the line kernel with the weighted
equal-time Gram kernel from `PathLaws.physical_airy_one_time_gram` for the
weight in BCF `PFeqKPZ`. -/
private theorem airy_weighted_factor_AB (α : PositiveTime) (b x y : ℝ) :
    let A := weightedAiryFactor α b
    let f := fun r => A x r * -A y r
    Integrable f airyHalfLineVolume ∧
    (∫ r, f r ∂airyHalfLineVolume) = -weightedAiryKernel α b x y := by
  intro A f
  let s := fun t => Real.sqrt (airyFermiWeight α b t)
  -- Specialize the Gram identity at zero and transfer it to the closed carrier.
  have hGram := (PathLaws.physical_airy_one_time_gram (fun i : Fin 0 => i.elim0)).2.1 x y
  let g := fun r : ℝ => PathLaws.physicalAiryProfile (x + r) * PathLaws.physicalAiryProfile (y + r)
  have hg : IntegrableOn g (Ioi 0) := hGram
  have hgi : Integrable (fun r : AiryHalfLine => g r.1) airyHalfLineVolume :=
    integrable_airy_half_line ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hg)
  have he : f = fun r : AiryHalfLine => ((-s x * g r.1 * s y : ℝ) : ℂ) := by
    funext r
    dsimp only [f, A, weightedAiryFactor, s, g]
    push_cast
    ring
  rw [he]
  refine ⟨((hgi.const_mul (-s x)).mul_const (s y)).ofReal, ?_⟩
  rw [airyHalfLineVolume, integral_subtype_comap measurableSet_Ici
    (fun r : ℝ => ((-s x * g r * s y : ℝ) : ℂ)), integral_complex_ofReal,
    integral_mul_const, integral_const_mul, integral_Ici_eq_integral_Ioi]
  unfold weightedAiryKernel PathLaws.physicalAirySpectralKernel
  rw [← Complex.ofReal_neg]
  change ((-s x * (∫ r in Ioi 0, g r) * s y : ℝ) : ℂ) = _
  simp only [g, lt_self_iff_false, ↓reduceIte, zero_mul, Real.exp_zero, one_mul]
  push_cast
  ring

/-- Multiplying the two square-root weights gives the half-line integrand
of BCF `PFeqKPZ` in the reverse direction of the second factor exchange. -/
private theorem airy_weighted_factor_BA (α : PositiveTime) (b x : ℝ) (r r' : AiryHalfLine) :
    -weightedAiryFactor α b x r * weightedAiryFactor α b x r' =
      -airyHalfLineIntegrand α b r r' x := by
  unfold weightedAiryFactor airyHalfLineIntegrand
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  have ht : 0 ≤ airyFermiWeight α b x := by unfold airyFermiWeight; positivity
  linear_combination -PathLaws.physicalAiryProfile (x + r.1) *
    PathLaws.physicalAiryProfile (x + r'.1) * Real.sq_sqrt ht

private theorem equal_fredholm_det_of_integral_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (K : X → X → ℂ) (L : Y → Y → ℂ) (hK : FredholmSeries μ K)
    (hL : ∀ m, Integrable (fredholmIntegrand L m) (Measure.pi fun _ => ν))
    (hcoeff : ∀ m, (∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ => μ)) =
      ∫ y, fredholmIntegrand L m y ∂(Measure.pi fun _ => ν)) :
    ∃ h : FredholmSeries ν L, fredholmDet μ K hK = fredholmDet ν L h := by
  refine ⟨⟨hL, hK.summable.congr fun m => ?_⟩, ?_⟩
  · simp only [hcoeff]
  · exact tsum_congr fun m => congrArg ((m.factorial : ℂ)⁻¹ * ·) (hcoeff m)

/-- BCF `PFLemKPZreformuation`. Laplace factorization, the sine integral, and
the Airy contour shift identify the contour determinant with the half-line determinant. -/
theorem airy_contour_fredholm_eq_half_line (α : PositiveTime) (b : ℝ) :
    ∃ (hC : ∀ w w', Integrable (airyCdrpContourIntegrand α b w w'))
      (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
      (hFC : FredholmSeries volume (airyCdrpContourKernel α b hC))
      (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r')),
      fredholmDet volume (airyCdrpContourKernel α b hC) hFC =
        fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL := by
  obtain ⟨h, hA, hB, hAB, hBA, hprod, g, hK, hg, hbound⟩ :=
    airy_contour_factor_products_integrable α b
  let A := airyContourFactor α b h
  let B := airyContourDualFactor α
  let hC w w' := (airy_contour_factor_AB α b h w w').1
  let hL r r' := (airy_contour_factor_BA α b h r r').2.1
  have hCont : (fun w w' => ∫ r, A w r * B r w' ∂airyHalfLineVolume) =
      airyCdrpContourKernel α b hC := by
    funext w w'
    exact (airy_contour_factor_AB α b h w w').2.2.symm
  have hHalf : (fun r r' => ∫ w, B r w * A w r') =
      (fun r r' => -airyHalfLineKernel α b hL r r') := by
    funext r r'
    exact (airy_contour_factor_BA α b h r r').2.2
  rw [hCont] at hK hbound
  -- The Gaussian row envelope starts the absolutely convergent contour series.
  have hFC : FredholmSeries volume (airyCdrpContourKernel α b hC) :=
    fredholm_series_of_row_bound volume (airyCdrpContourKernel α b hC) hK g hg hbound
  -- Exchange the two factors at each degree, then transport the series.
  have hCoefficients (m : ℕ) :=
    fredholm_coefficient_factor_exchange volume airyHalfLineVolume A B m hA hB hAB hBA (hprod m)
  simp only [hCont, hHalf] at hCoefficients
  obtain ⟨hFL, hdet⟩ := equal_fredholm_det_of_integral_eq volume airyHalfLineVolume
    (airyCdrpContourKernel α b hC) (fun r r' => -airyHalfLineKernel α b hL r r') hFC
    (fun m => (hCoefficients m).2.1) (fun m => (hCoefficients m).2.2)
  exact ⟨hC, hL, hFC, hFL, hdet⟩

/-- Exchange the weighted factors of BCF `PFeqKPZ` using
`PathLaws.physical_airy_one_time_gram` to obtain the weighted equal-time determinant. -/
theorem airy_half_line_fredholm_eq_weighted (α : PositiveTime) (b : ℝ) :
    ∃ (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
      (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r'))
      (hFM : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y)),
      fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL =
        fredholmDet volume (fun x y => -weightedAiryKernel α b x y) hFM := by
  obtain ⟨_, hL, _, hFL, _⟩ := airy_contour_fredholm_eq_half_line α b
  let A := weightedAiryFactor α b
  let B := fun r x => -A x r
  obtain ⟨hA, hB, hAB, hBA, hprod⟩ := airy_weighted_factor_integrability α b
  have hFull : (fun x y => ∫ r, A x r * B r y ∂airyHalfLineVolume) =
      (fun x y => -weightedAiryKernel α b x y) := by
    funext x y
    exact (airy_weighted_factor_AB α b x y).2
  have hHalf : (fun r r' => ∫ x, B r x * A x r') =
      (fun r r' => -airyHalfLineKernel α b hL r r') := by
    funext r r'
    change (∫ x, -weightedAiryFactor α b x r * weightedAiryFactor α b x r') = _
    simp_rw [airy_weighted_factor_BA]
    exact integral_neg _
  -- The half-line series from the first exchange now supplies the summability.
  have hCoefficients (m : ℕ) :=
    fredholm_coefficient_factor_exchange volume airyHalfLineVolume A B m hA hB hAB hBA (hprod m)
  simp only [hFull, hHalf] at hCoefficients
  obtain ⟨hFM, hdet⟩ := equal_fredholm_det_of_integral_eq airyHalfLineVolume volume
    (fun r r' => -airyHalfLineKernel α b hL r r') (fun x y => -weightedAiryKernel α b x y) hFL
    (fun m => (hCoefficients m).1) (fun m => (hCoefficients m).2.2.symm)
  exact ⟨hL, hFL, hFM, hdet⟩

end

end KPZErgodicity.GridTail
