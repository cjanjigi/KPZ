module

public import PathLaws.LastPassage.WeightedAiryFactorizationDefs
public import PathLaws.Measure.ComplexFredholmSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Pi
import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


@[expose] public section

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped BigOperators

noncomputable section

/-- The Laplace integral for the denominator in BCF `PFLemKPZreformuation`,
with the endpoint zero included in the parameter space. -/
theorem airy_laplace_integral_half_line (u : ℂ) (hu : 0 < u.re) :
    IntegrableOn (fun r : ℝ => Complex.exp (-u * r)) (Ici 0) ∧
    (∫ r : ℝ in Ici 0, Complex.exp (-u * r)) = u⁻¹ := by
  have hneg : (-u).re < 0 := by simpa using hu
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi hneg 0), ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi hneg]
  simp [one_div]

/-- The complex vertical integral in BCF `PFLemKPZreformuation` equals the real
Airy profile by `PathLaws.integral_airyVertical_eq` and conjugation symmetry. -/
private theorem airy_vertical_integral_eq_profile (x c : ℝ) (hc : 0 < c) :
    Integrable (PathLaws.airyVertical x c) ∧
    (∫ t : ℝ, PathLaws.airyVertical x c t) / (2 * Real.pi) =
      (PathLaws.physicalAiryProfile x : ℂ) := by
  refine ⟨PathLaws.integrable_airyVertical x hc, ?_⟩
  -- Shift to the line defining the physical Airy profile.
  rw [(PathLaws.integral_airyVertical_eq x hc zero_lt_one).2.2]
  let f := PathLaws.airyVertical x 1
  have hf := PathLaws.integrable_airyVertical x zero_lt_one
  have hreflect (t : ℝ) : starRingEnd ℂ (f t) = f (-t) := by
    norm_num [f, PathLaws.airyVertical, PathLaws.airyEntire, ← Complex.exp_conj, neg_mul]
    rw [map_ofNat, one_div]
  -- Reflection shows the integral is real.
  have hconj : starRingEnd ℂ (∫ t : ℝ, f t) = ∫ t : ℝ, f t := by
    rw [← integral_conj]
    simp_rw [hreflect]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hre : ((∫ t : ℝ, f t).re : ℂ) = ∫ t : ℝ, f t := by
    have him : (∫ t : ℝ, f t).im = 0 := by
      have he := congrArg Complex.im hconj
      rw [Complex.conj_im] at he
      linarith
    exact Complex.ext (by simp) (by simpa using him.symm)
  have heq (t : ℝ) : f t =
      Complex.exp ((1 + (t : ℂ) * Complex.I) ^ 3 / 3 -
        (x : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    simp only [f, PathLaws.airyVertical, PathLaws.airyEntire, Complex.ofReal_one]
    congr 1
    push_cast
    ring
  change (∫ t : ℝ, f t) / (2 * Real.pi) = _
  rw [← hre, PathLaws.physicalAiryProfile, Complex.ofReal_mul]
  simp_rw [← heq]
  have hreal : (∫ t : ℝ, (f t).re) = (∫ t : ℝ, f t).re := integral_re hf
  rw [hreal]
  push_cast
  ring

/-- The sine integral in BCF `PFLemKPZreformuation` at `S = exp (-α * b)`.
The substitution by the Fermi weight gives the beta integral, which is
evaluated by `Complex.Gamma_mul_Gamma_one_sub`. -/
private theorem airy_mellin_integral (α b : ℝ) (hα : 0 < α) (h : ℂ)
    (h₀ : 0 < h.re) (h₁ : h.re < 1) :
    let f : ℝ → ℂ := fun x =>
      ((1 + Real.exp (α * (b - x)))⁻¹ : ℝ) * Complex.exp (-(h * (α : ℂ)) * (x : ℂ))
    Integrable f ∧
    (∫ x : ℝ, f x) =
      (α : ℂ)⁻¹ * Real.pi * Complex.exp (h * (-α * b : ℝ)) /
        Complex.sin (Real.pi * h) := by
  let t : ℝ → ℝ := fun x => (1 + Real.exp (α * (b - x)))⁻¹
  let g : ℝ → ℂ := fun v => (v : ℂ) ^ (-h) * (1 - (v : ℂ)) ^ (h - 1)
  let C : ℂ := (α : ℂ)⁻¹ * Complex.exp (h * (-α * b : ℝ))
  have htpos (x : ℝ) : 0 < t x := by dsimp [t]; positivity
  have htlt (x : ℝ) : t x < 1 := by
    apply inv_lt_one_of_one_lt₀
    linarith [Real.exp_pos (α * (b - x))]
  have hcomp (x : ℝ) : 1 - t x = Real.exp (α * (b - x)) * t x := by
    dsimp [t]
    field_simp
    ring
  have hderiv (x : ℝ) : HasDerivAt t (α * t x * (1 - t x)) x := by
    have hd := ((hasDerivAt_const x α).mul ((hasDerivAt_const x b).sub (hasDerivAt_id x))).exp
    have hd' : HasDerivAt (fun y => 1 + Real.exp (α * (b - y)))
        (Real.exp (α * (b - x)) * -α) x := by
      exact (show HasDerivAt (fun y => Real.exp (α * (b - y)))
        (Real.exp (α * (b - x)) * -α) x from by simpa using hd).const_add 1
    have hinv := hd'.inv (by positivity)
    convert hinv using 1
    rw [hcomp]
    dsimp [t]
    field_simp
  have hinj : Function.Injective t := by
    intro x y hxy
    have he := inv_injective hxy
    have hexp := Real.exp_injective (add_left_cancel he)
    nlinarith [show α * (b - x) = α * (b - y) from hexp]
  -- The Fermi weight parametrizes the open beta-integral interval.
  have hrange : t '' (univ : Set ℝ) = Ioo 0 1 := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨htpos x, htlt x⟩
    · intro hv
      have hvpos : (0 : ℝ) < v := hv.1
      have hvlt : v < 1 := hv.2
      have hr : 0 < v⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ hvpos |>.mpr hvlt)
      refine ⟨b - Real.log (v⁻¹ - 1) / α, mem_univ _, ?_⟩
      dsimp [t]
      rw [show α * (b - (b - Real.log (v⁻¹ - 1) / α)) = Real.log (v⁻¹ - 1) by
        field_simp; ring, Real.exp_log hr]
      ring_nf
      exact inv_inv v
  have h₁h : 0 < (1 - h).re := by simpa using sub_pos.mpr h₁
  have hg0 : IntervalIntegrable g volume 0 1 := by
    simpa [g] using Complex.betaIntegral_convergent h₁h h₀
  have hg : IntegrableOn g (Ioo 0 1) := hg0.1.mono_set Ioo_subset_Ioc_self
  have hbeta : (∫ v : ℝ in Ioo 0 1, g v) = (Real.pi : ℂ) / Complex.sin (Real.pi * h) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    calc
      _ = Complex.betaIntegral (1 - h) h := by simp [Complex.betaIntegral, g]
      _ = Complex.Gamma h * Complex.Gamma (1 - h) := by
        rw [mul_comm, Complex.Gamma_mul_Gamma_eq_betaIntegral h₁h h₀]
        simp
      _ = _ := Complex.Gamma_mul_Gamma_one_sub h
  let G : ℝ → ℂ := fun x => |α * t x * (1 - t x)| • g (t x)
  have hG : Integrable G := by
    have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hderiv x).hasDerivWithinAt) hinj.injOn g
    rw [hrange, integrableOn_univ] at hchange
    exact hchange.mp hg
  have hGI : (∫ x : ℝ, G x) = ∫ v : ℝ in Ioo 0 1, g v := by
    simpa only [hrange, Measure.restrict_univ, G] using
      (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (hderiv x).hasDerivWithinAt) hinj.injOn g).symm
  -- Expand the beta powers using positive bases and the logistic ratio.
  have hpoint (x : ℝ) :
      C * G x = (t x : ℂ) * Complex.exp (-(h * (α : ℂ)) * (x : ℂ)) := by
    have hp := htpos x
    have hq := sub_pos.mpr (htlt x)
    have hlog : Real.log (1 - t x) = α * (b - x) + Real.log (t x) := by
      rw [hcomp, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
    have htne : (t x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hqne : (1 : ℂ) - (t x : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hαne : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    dsimp only [G, g]
    rw [abs_of_pos (mul_pos (mul_pos hα hp) hq), Complex.real_smul,
      Complex.cpow_def_of_ne_zero htne, Complex.cpow_def_of_ne_zero hqne]
    have hlog₁ : Complex.log (1 - (t x : ℂ)) = ((α * (b - x) + Real.log (t x) : ℝ) : ℂ) := by
      rw [← hlog, Complex.ofReal_log hq.le]
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← Complex.ofReal_log hp.le, hlog₁]
    simp only [C, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add]
    have hqexp : (1 : ℂ) - (t x : ℂ) =
        Complex.exp ((α : ℂ) * ((b : ℂ) - (x : ℂ)) + (Real.log (t x) : ℂ)) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_exp, ← hlog, Real.exp_log hq]
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hqexp]
    let L : ℂ := Real.log (t x)
    let U : ℂ := (α : ℂ) * ((b : ℂ) - (x : ℂ)) + L
    change (α : ℂ)⁻¹ * Complex.exp (h * ((-α : ℝ) * (b : ℂ))) *
      ((α : ℂ) * (t x : ℂ) * Complex.exp U *
        (Complex.exp (L * -h) * Complex.exp (U * (h - 1)))) = _
    calc
      _ = (t x : ℂ) * ((α : ℂ)⁻¹ * (α : ℂ)) *
          (Complex.exp (h * ((-α : ℝ) * (b : ℂ))) *
            (Complex.exp U * (Complex.exp (L * -h) * Complex.exp (U * (h - 1))))) := by ring
      _ = _ := by
        rw [inv_mul_cancel₀ hαne, mul_one]
        simp only [← Complex.exp_add]
        congr 2
        dsimp [U]
        push_cast
        ring
  dsimp only
  constructor
  · simpa only [hpoint] using hG.const_mul C
  · change (∫ x : ℝ, (t x : ℂ) * Complex.exp (-(h * (α : ℂ)) * (x : ℂ))) = _
    simp_rw [← hpoint]
    rw [integral_const_mul, hGI, hbeta]
    dsimp [C]
    ring

/-- On either side of zero the Fermi weight of BCF `PFeqKPZ` leaves an
decaying exponential after multiplication by the shifted Airy bound.
`PathLaws.Polymer.OCY.integrable_exp_neg_mul_abs` gives its integrability. -/
theorem airy_fermi_sqrt_decay (α b : ℝ) (hα : 0 < α) :
    let c := α / 4
    let D := max 1 (Real.exp (-α * b / 2))
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) ∧
    ∀ x : ℝ, Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ * Real.exp (-c * x) ≤
      D * Real.exp (-c * |x|) := by
  let c := α / 4
  have hc : 0 < c := by positivity
  refine ⟨integrable_exp_neg_mul_abs c hc, fun x => ?_⟩
  · by_cases hx : 0 ≤ x
    · -- To the right the Fermi weight is at most one.
      have hle : (1 + Real.exp (α * (b - x)))⁻¹ ≤ 1 :=
        ((inv_le_inv₀ (by positivity : 0 < 1 + Real.exp (α * (b - x)))
          (by positivity : (0 : ℝ) < 1)).mpr
          (by linarith [Real.exp_pos (α * (b - x))])).trans_eq inv_one
      rw [abs_of_nonneg hx]
      refine mul_le_mul_of_nonneg_right (?_ : Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ ≤ _) (by positivity)
      have hs : Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hle
      exact hs.trans (le_max_left _ _)
    · -- To the left use the Fermi numerator to offset the Airy growth.
      have he : Real.exp (α * (b - x)) ≤ 1 + Real.exp (α * (b - x)) := by linarith
      have hs : Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ ≤
          Real.exp (-(α * (b - x)) / 2) := by
        rw [Real.exp_half, Real.exp_neg]
        exact Real.sqrt_le_sqrt ((inv_le_inv₀
          (by positivity : 0 < 1 + Real.exp (α * (b - x))) (Real.exp_pos _)).mpr he)
      rw [abs_of_nonpos (le_of_not_ge hx)]
      calc
        _ ≤ Real.exp (-(α * (b - x)) / 2) * Real.exp (-c * x) :=
          mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
        _ = Real.exp (-α * b / 2) * Real.exp (-c * -x) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [c]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- The square-root weighted Airy factor for BCF `PFeqKPZ` has a separable
exponential bound, by `PathLaws.exists_airyContour_exp_bound`. -/
theorem airy_weighted_profile_bound (α b : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x r : ℝ,
      |Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ * PathLaws.physicalAiryProfile (x + r)| ≤
        C * Real.exp (-(α / 4) * |x|) * Real.exp (-(α / 4) * r) := by
  let c := α / 4
  have hc : 0 < c := by positivity
  let D := max 1 (Real.exp (-α * b / 2))
  obtain ⟨_, _, K, hK, hbound⟩ := PathLaws.exists_airyContour_exp_bound hc
  have hprofile (y : ℝ) : |PathLaws.physicalAiryProfile y| ≤ K * Real.exp (-c * y) := by
    have hI := (airy_vertical_integral_eq_profile y 1 zero_lt_one).2
    have he := congrArg Complex.re hI
    have hπ : (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hπ, Complex.div_ofReal_re, Complex.ofReal_re] at he
    rw [← he]
    exact hbound y
  refine ⟨K * D, mul_nonneg hK ((le_max_left _ _).trans' zero_le_one), fun x r => ?_⟩
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ * (K * Real.exp (-c * (x + r))) :=
      mul_le_mul_of_nonneg_left (hprofile (x + r)) (Real.sqrt_nonneg _)
    _ = K * (Real.sqrt (1 + Real.exp (α * (b - x)))⁻¹ * Real.exp (-c * x)) *
        Real.exp (-c * r) := by rw [mul_add, Real.exp_add]; ring
    _ ≤ _ := by
      have hh := (airy_fermi_sqrt_decay α b hα).2 x
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK)
        (Real.exp_nonneg (-c * r))

/-- The two Airy contours after the sine substitution in BCF
`PFLemKPZreformuation` give the Airy product in `PFeqKPZ`. The joint
integrability permits placing the real Fermi integration on the outside. -/
theorem airy_fermi_contour_integrals (α b r r' : ℝ) (hα : 0 < α) :
    let c := α / 4
    let t := fun x : ℝ => (1 + Real.exp (α * (b - x)))⁻¹
    let F := fun p : (ℝ × ℝ) × ℝ =>
      -(t p.2 : ℂ) * (PathLaws.airyVertical (p.2 + r) c (-p.1.1) *
        PathLaws.airyVertical (p.2 + r') c p.1.2) / (2 * Real.pi) ^ 2
    Integrable F ((volume.prod volume).prod volume) ∧
    ∀ x : ℝ,
      Integrable (fun p : ℝ × ℝ => F (p, x)) (volume.prod volume) ∧
      (∫ p : ℝ × ℝ, F (p, x) ∂(volume.prod volume)) =
        ((-(t x * PathLaws.physicalAiryProfile (x + r) *
          PathLaws.physicalAiryProfile (x + r')) : ℝ) : ℂ) := by
  intro c t F
  have hc : 0 < c := by dsimp [c]; positivity
  let D := max 1 (Real.exp (-α * b / 2))
  have ht (x : ℝ) : 0 ≤ t x := by dsimp [t]; positivity
  have hdecay (x : ℝ) : t x * Real.exp (-c * x) ^ 2 ≤ (D * Real.exp (-c * |x|)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) ((airy_fermi_sqrt_decay α b hα).2 x) 2
    rwa [mul_pow, Real.sq_sqrt (ht x)] at h
  let G : ℝ → ℝ := fun w => Real.exp (-c * w ^ 2)
  have hG : Integrable G := integrable_exp_neg_mul_sq hc
  let C := Real.exp (c ^ 3 / 3 - r * c) * Real.exp (c ^ 3 / 3 - r' * c) / (2 * Real.pi) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hX : Integrable (fun x : ℝ => C * (D * Real.exp (-c * |x|)) ^ 2) := by
    refine ((airy_fermi_sqrt_decay (2 * α) b (by positivity)).1.const_mul (C * D ^ 2)).congr
      (Eventually.of_forall fun x => ?_)
    change C * D ^ 2 * Real.exp (-(2 * α / 4) * |x|) = C * (D * Real.exp (-c * |x|)) ^ 2
    rw [show -(2 * α / 4) * |x| = -c * |x| + -c * |x| by dsimp [c]; ring, Real.exp_add]
    ring
  refine ⟨?_, fun x => ?_⟩
  · -- Two Gaussians control the contour coordinates and Fermi decay controls the real coordinate.
    have hm : Measurable F := by
      dsimp [F, t, PathLaws.airyVertical, PathLaws.airyEntire]
      fun_prop
    apply ((hG.mul_prod hG).mul_prod hX).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun ⟨⟨w, z⟩, x⟩ => ?_
    change ‖F ((w, z), x)‖ ≤ (G w * G z) * (C * (D * Real.exp (-c * |x|)) ^ 2)
    simp only [F, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, neg_sq,
      Real.norm_of_nonneg (ht x), PathLaws.norm_airyVertical, Complex.norm_two,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc
      _ = (G w * G z) * (C * (t x * Real.exp (-c * x) ^ 2)) := by
        rw [show c ^ 3 / 3 - (x + r) * c - c * w ^ 2 = c ^ 3 / 3 - r * c + -c * x + -(c * w ^ 2) by ring,
          show c ^ 3 / 3 - (x + r') * c - c * z ^ 2 = c ^ 3 / 3 - r' * c + -c * x + -(c * z ^ 2) by ring]
        simp only [C, G, Real.exp_add, neg_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdecay x) hC) (by
        dsimp [G]
        positivity)
  · -- Reflect the negative contour and apply the two normalized Airy integral identities.
    let f := fun w : ℝ => PathLaws.airyVertical (x + r) c (-w)
    let g := PathLaws.airyVertical (x + r') c
    have hf₀ := airy_vertical_integral_eq_profile (x + r) c hc
    have hg := airy_vertical_integral_eq_profile (x + r') c hc
    have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hf : Integrable f := hn.integrable_comp_of_integrable hf₀.1
    have hreflect : (∫ w : ℝ, f w) = ∫ w : ℝ, PathLaws.airyVertical (x + r) c w :=
      hn.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (PathLaws.airyVertical (x + r) c)
    let M : ℂ := -(t x : ℂ) / (2 * Real.pi) ^ 2
    have he (p : ℝ × ℝ) : F (p, x) = M * (f p.1 * g p.2) := by
      dsimp only [F, M, f, g]
      ring
    simp_rw [he]
    refine ⟨(hf.mul_prod hg.1).const_mul M, ?_⟩
    rw [integral_const_mul, integral_prod_mul, hreflect]
    calc
      _ = -(t x : ℂ) *
          ((∫ w : ℝ, PathLaws.airyVertical (x + r) c w) / (2 * Real.pi)) *
          ((∫ z : ℝ, g z) / (2 * Real.pi)) := by dsimp only [M]; ring
      _ = _ := by rw [hf₀.2, hg.2]; push_cast; ring

private theorem mellin_argument_eq (α : PositiveTime) (w z : ℝ) :
    (α.1 : ℂ)⁻¹ * ((α.1 / 2 : ℝ) + (z - w : ℝ) * Complex.I) =
      (1 / 2 : ℂ) + (((z - w) / α.1 : ℝ) : ℂ) * Complex.I := by
  have hα : (α.1 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < α.1 from α.2).ne'
  push_cast
  field_simp

/-- The sine factor on the contours in BCF `PFLemKPZreformuation` is the
absolutely convergent Fermi-weight integral from `airy_mellin_integral`. -/
theorem airy_mellin_factor_eq_integral (α : PositiveTime) (b w z : ℝ) :
    let u : ℂ := (α.1 / 2 : ℝ) + (z - w : ℝ) * Complex.I
    let f : ℝ → ℂ := fun x =>
      ((1 + Real.exp (α.1 * (b - x)))⁻¹ : ℝ) * Complex.exp (-u * (x : ℂ))
    Integrable f ∧ airyMellinFactor α b w z = ∫ x : ℝ, f x := by
  dsimp only
  let u : ℂ := (α.1 / 2 : ℝ) + (z - w : ℝ) * Complex.I
  let h := (α.1 : ℂ)⁻¹ * u
  have hα : (α.1 : ℂ) ≠ 0 := by exact_mod_cast (show 0 < α.1 from α.2).ne'
  have hre : h.re = 1 / 2 := by
    change ((α.1 : ℂ)⁻¹ * _).re = _
    rw [mellin_argument_eq]
    norm_num [Complex.add_re, Complex.mul_re]
  have hmul : h * (α.1 : ℂ) = u := by dsimp [h]; field_simp
  have hI := airy_mellin_integral α.1 b α.2 h (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [hmul] at hI
  exact ⟨hI.1, hI.2.symm⟩

/-- On the contours of BCF `PFeqKPZtilde`, the sine denominator is a
hyperbolic cosine of modulus at least one. -/
theorem norm_airy_mellin_le (α : PositiveTime) (b w z : ℝ) :
    ‖airyMellinFactor α b w z‖ ≤ α.1⁻¹ * Real.pi * Real.exp (-α.1 * b / 2) := by
  let y : ℝ := Real.pi * ((z - w) / α.1)
  -- At real part one half the sine denominator is a real hyperbolic cosine.
  have hs : Complex.sin ((Real.pi : ℂ) * (1 / 2 + (((z - w) / α.1 : ℝ) : ℂ) * Complex.I)) =
      (Real.cosh y : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + (((z - w) / α.1 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 + (y : ℂ) * Complex.I by dsimp [y]; push_cast; ring]
    rw [Complex.sin_add_mul_I, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, zero_mul, add_zero, Complex.ofReal_cosh]
  unfold airyMellinFactor
  dsimp only
  rw [mellin_argument_eq, hs, norm_div, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
  have hα : 0 < α.1 := α.2
  rw [Real.norm_of_nonneg hα.le, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg ((Real.one_le_cosh y).trans' zero_le_one)]
  have hre : (((1 / 2 : ℂ) + (((z - w) / α.1 : ℝ) : ℂ) * Complex.I) *
      ((-α.1 * b : ℝ) : ℂ)).re = -α.1 * b / 2 := by
    simp [Complex.mul_re, Complex.add_re]
    ring
  rw [hre]
  exact div_le_self (by positivity) (Real.one_le_cosh y)

private theorem norm_det_le_factorial_prod {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (a b : Fin m → ℝ)
    (hM : ∀ i j, ‖M i j‖ ≤ a i * b j) :
    ‖M.det‖ ≤ (m.factorial : ℝ) * ((∏ i, a i) * (∏ i, b i)) := by
  classical
  -- The bound for a single permutation is independent of the permutation.
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin m)) :
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ ≤ (∏ i, a i) * (∏ i, b i) := by
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
    rw [norm_mul, hs, one_mul, norm_prod]
    calc
      _ ≤ ∏ i, a (σ i) * b i :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hM (σ i) i)
      _ = _ := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), (∏ i, a i) * (∏ i, b i) :=
      Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by simp [Fintype.card_perm]

/-- Separable bounds give the two entry-integrability conditions and the
absolute determinant-product integrability used in BCF `PFLemKPZreformuation`. -/
theorem airy_factor_product_integrable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (A : X → Y → ℂ) (B : Y → X → ℂ)
    (hA : Measurable (fun p : X × Y => A p.1 p.2))
    (hB : Measurable (fun p : Y × X => B p.1 p.2))
    (a₁ a₂ : X → ℝ) (b₁ b₂ : Y → ℝ)
    (ha₁ : ∀ x, 0 ≤ a₁ x) (ha₂ : ∀ x, 0 ≤ a₂ x)
    (hb₁ : ∀ y, 0 ≤ b₁ y) (hb₂ : ∀ y, 0 ≤ b₂ y)
    (ha : Integrable (fun x => a₁ x * a₂ x) μ)
    (hb : Integrable (fun y => b₁ y * b₂ y) ν)
    (hAn : ∀ x y, ‖A x y‖ ≤ a₁ x * b₁ y)
    (hBn : ∀ y x, ‖B y x‖ ≤ b₂ y * a₂ x) :
    (∀ x x', Integrable (fun y => A x y * B y x') ν) ∧
    (∀ y y', Integrable (fun x => B y x * A x y') μ) ∧
    ∀ m, Integrable (fredholmFactorProduct A B m)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) := by
  refine ⟨fun x x' => ?_, fun y y' => ?_, fun m => ?_⟩
  · have hmeas := (hA.comp (measurable_const.prodMk measurable_id :
        Measurable (fun y : Y => (x, y)))).mul
      (hB.comp (measurable_id.prodMk measurable_const : Measurable (fun y : Y => (y, x'))))
    refine (hb.const_mul (a₁ x * a₂ x')).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    calc
      _ ≤ (a₁ x * b₁ y) * (b₂ y * a₂ x') :=
        mul_le_mul (hAn x y) (hBn y x') (norm_nonneg _) (mul_nonneg (ha₁ _) (hb₁ _))
      _ = _ := by ring
  · have hmeas := (hB.comp (measurable_const.prodMk measurable_id :
        Measurable (fun x : X => (y, x)))).mul
      (hA.comp (measurable_id.prodMk measurable_const : Measurable (fun x : X => (x, y'))))
    refine (ha.const_mul (b₂ y * b₁ y')).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    calc
      _ ≤ (b₂ y * a₂ x) * (a₁ x * b₁ y') :=
        mul_le_mul (hBn y x) (hAn x y') (norm_nonneg _) (mul_nonneg (hb₂ _) (ha₂ _))
      _ = _ := by ring
  -- Multiply the two determinant bounds and factor the coordinate majorant.
  have hAx (i j : Fin m) : Measurable (fun p : (Fin m → X) × (Fin m → Y) =>
      A (p.1 i) (p.2 j)) :=
    hA.comp (show Measurable (fun p : (Fin m → X) × (Fin m → Y) => (p.1 i, p.2 j)) from
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hBx (i j : Fin m) : Measurable (fun p : (Fin m → X) × (Fin m → Y) =>
      B (p.2 i) (p.1 j)) :=
    hB.comp (show Measurable (fun p : (Fin m → X) × (Fin m → Y) => (p.2 i, p.1 j)) from
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_fst))
  have hmeas : Measurable (fredholmFactorProduct A B m) :=
    (continuous_id.matrix_det.measurable.comp (Measurable.of_eval_matrix _ hAx)).mul
      (continuous_id.matrix_det.measurable.comp (Measurable.of_eval_matrix _ hBx))
  have hx := Integrable.fintype_prod (fun _ : Fin m => ha)
  have hy := Integrable.fintype_prod (fun _ : Fin m => hb)
  refine ((hx.mul_prod hy).const_mul ((m.factorial : ℝ) ^ 2)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [fredholmFactorProduct, norm_mul]
  have h₁ := norm_det_le_factorial_prod (Matrix.of fun i j => A (p.1 i) (p.2 j))
    (fun i => a₁ (p.1 i)) (fun i => b₁ (p.2 i))
    (fun i j => hAn (p.1 i) (p.2 j))
  have h₂ := norm_det_le_factorial_prod (Matrix.of fun i j => B (p.2 i) (p.1 j))
    (fun i => b₂ (p.2 i)) (fun i => a₂ (p.1 i))
    (fun i j => hBn (p.2 i) (p.1 j))
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  simp_rw [Finset.prod_mul_distrib]
  ring

/-- In BCF `PFLemKPZreformuation`, integrating a separable majorant of the
factor product gives an integrable row bound for the composed kernel. -/
theorem airy_factor_composition_row_bound {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    (A : X → Y → ℂ) (B : Y → X → ℂ)
    (hA : Measurable (fun p : X × Y => A p.1 p.2))
    (hB : Measurable (fun p : Y × X => B p.1 p.2))
    (hAB : ∀ x x', Integrable (fun y => A x y * B y x') ν)
    (a : X → ℝ) (q : Y → ℝ) (ha : Integrable a μ) (hq : Integrable q ν)
    (hbound : ∀ x x' y, ‖A x y * B y x'‖ ≤ a x * q y) :
    let K := fun x x' => ∫ y, A x y * B y x' ∂ν
    let g := fun x => a x * ∫ y, q y ∂ν
    Measurable (fun p : X × X => K p.1 p.2) ∧ Integrable g μ ∧
      ∀ x x', ‖K x x'‖ ≤ g x := by
  intro K g
  have hm₁ := hA.comp (show Measurable (fun p : (X × X) × Y => (p.1.1, p.2)) from
    (measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm₂ := hB.comp (show Measurable (fun p : (X × X) × Y => (p.2, p.1.2)) from
    measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm : Measurable (fun p : (X × X) × Y => A p.1.1 p.2 * B p.2 p.1.2) := hm₁.mul hm₂
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, ha.mul_const _, fun x x' => ?_⟩
  calc
    ‖K x x'‖ ≤ ∫ y, ‖A x y * B y x'‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, a x * q y ∂ν := integral_mono (hAB x x').norm (hq.const_mul _) (hbound x x')
    _ = g x := integral_const_mul _ _

end

end KPZErgodicity.GridTail
