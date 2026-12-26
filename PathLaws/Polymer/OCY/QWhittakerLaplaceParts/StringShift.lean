module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.LinearAlgebra.Lagrange
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorCharts
import PathLaws.Whittaker.GustafsonShiftAux
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.OpenMoment
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

section
open Complex Filter MeasureTheory Metric Set
open scoped Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

-- Translate a horizontal segment inside the regular region. The derivative
-- with respect to the complex translation is the endpoint difference.
private theorem horizontal_derivative {b a : ℝ} (hba : b ≤ a)
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    {z : ℂ} (hz : ∀ x ∈ Icc b a, (x : ℂ) + z ∈ U) :
    IntervalIntegrable (fun x : ℝ => g (x + z)) volume b a ∧
      HasDerivAt (fun w : ℂ => ∫ x : ℝ in b..a, g (x + w))
        (g (a + z) - g (b + z)) z := by
  have hc : Continuous (fun x : ℝ => (x : ℂ) + z) := by fun_prop
  obtain ⟨d, hd, hsub⟩ := (isCompact_Icc.image hc).exists_thickening_subset_open hU
    (image_subset_iff.mpr hz)
  have hmem (w : ℂ) (hw : w ∈ closedBall z (d / 2)) (x : ℝ) (hx : x ∈ Icc b a) :
      (x : ℂ) + w ∈ U := by
    apply hsub
    refine mem_thickening_iff.mpr ⟨x + z, ⟨x, hx, rfl⟩, ?_⟩
    rw [dist_add_left]
    exact (mem_closedBall.mp hw).trans_lt (half_lt_self hd)
  have hc' : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) + p.1) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z (d / 2)).prod (isCompact_Icc (a := b) (b := a))
    ).exists_bound_of_continuousOn ((hg.deriv hU).continuousOn.comp hc'.continuousOn
      (fun p hp => hmem p.1 hp.1 p.2 hp.2))
  have hi : IntervalIntegrable (fun x : ℝ => g (x + z)) volume b a :=
    (hg.continuousOn.comp hc.continuousOn hz).intervalIntegrable_of_Icc hba
  have hsub' : uIoc b a ⊆ Icc b a := by rw [uIoc_of_le hba]; exact Ioc_subset_Icc_self
  have hdg (w : ℂ) (x : ℝ) (hx : (x : ℂ) + w ∈ U) :
      HasDerivAt g (deriv g (x + w)) (x + w) :=
    (hg.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ) => g (x + w)) (F' := fun w x => deriv g (x + w))
    (bound := fun _ => C) (closedBall_mem_nhds z (half_pos hd))
    (by
      filter_upwards [closedBall_mem_nhds z (half_pos hd)] with w hw
      exact ((hg.continuousOn.comp (show Continuous (fun x : ℝ => (x : ℂ) + w) by
        fun_prop).continuousOn (hmem w hw)).mono hsub').aestronglyMeasurable measurableSet_uIoc)
    hi ((((hg.deriv hU).continuousOn.comp hc.continuousOn hz).mono hsub').aestronglyMeasurable
      measurableSet_uIoc)
    (ae_of_all _ fun x hx w hw => hC (w,x) ⟨hw, hsub' hx⟩)
    intervalIntegrable_const (ae_of_all _ fun x hx w hw => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hdg w x (hmem w hw x (hsub' hx))).comp w ((hasDerivAt_id w).const_add (x : ℂ)))
  refine ⟨hi, ?_⟩
  have he : (∫ x : ℝ in b..a, deriv g (x + z)) = g (a + z) - g (b + z) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => g (x + z)) _ hh.1
    intro x hx
    rw [uIcc_of_le hba] at hx
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hdg z x (hz x hx)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const z)).comp_ofReal
  rw [← he]
  exact hh.2

private abbrev vPoint (x t : ℝ) := (qLaplaceContour x t).1
private abbrev vTangent (t : ℝ) := (qLaplaceContour 0 t).2

private theorem vPoint_translate (x t : ℝ) : (x : ℂ) + vPoint 0 t = vPoint x t := by
  simp only [vPoint, qLaplaceContour, zero_add, Complex.ofReal_add, add_sub_assoc]

private theorem vPoint_continuous (x : ℝ) : Continuous (vPoint x) := by
  unfold vPoint qLaplaceContour
  dsimp only
  fun_prop

private theorem vPoint_deriv (x t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (vPoint x) (vTangent t) t :=
  hasDerivAt_sliceChart x 0 t false (fun _ => ht)

private theorem vPoint_slit {x : ℝ} {y : ℂ} (t : ℝ) :
    (x * Real.tan φ < sectorMargin y → y - vPoint x t ∈ slitPlane) ∧
    (sectorMargin y < x * Real.tan φ → vPoint x t - y ∈ slitPlane) := by
  have h := ray_margin x t
  change sectorMargin (vPoint x t) = _ at h
  have hpos := tan_φ_pos
  constructor <;> intro hlt <;> apply or_iff_not_imp_left.mpr <;> intro hle he <;>
    rw [Complex.sub_im, sub_eq_zero] at he <;>
    rw [Complex.sub_re, not_lt, sub_nonpos] at hle <;>
    unfold sectorMargin at h hlt <;> simp only [he] at h hlt <;> linarith [mul_le_mul_of_nonneg_right hle hpos.le]

-- At an endpoint above or below the pole the horizontal integral of the
-- principal part uses a single branch. Reversing the left logarithm gives ±πi.
private theorem horizontal_jump {b a : ℝ} {y z : ℂ} (hzy : z.im ≠ y.im)
    {g : ℂ → ℂ} (hi : IntervalIntegrable (fun x : ℝ => dslope g y (x + z)) volume b a) :
    IntervalIntegrable (fun x : ℝ => g (x + z) / (x + z - y)) volume b a ∧
      (∫ x : ℝ in b..a, dslope g y (x + z)) +
        g y * (log (a + z - y) - log (y - (b + z))) =
      (∫ x : ℝ in b..a, g (x + z) / (x + z - y)) +
        g y * (if y.im < z.im then (Real.pi : ℂ) * I else -(Real.pi : ℂ) * I) := by
  have hs (x : ℝ) : (x : ℂ) + z - y ∈ slitPlane :=
    Or.inr (by simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, zero_add]
      using sub_ne_zero.mpr hzy)
  have hi' : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + z - y)⁻¹) volume b a :=
    (show Continuous (fun x : ℝ => ((x : ℂ) + z - y)⁻¹) from
      (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + z - y)).inv₀
        fun x => slitPlane_ne_zero (hs x)).intervalIntegrable _ _
  have he : (∫ x : ℝ in b..a, ((x : ℂ) + z - y)⁻¹) =
      log (a + z - y) - log (b + z - y) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (x + z - y)) _ hi'
    intro x _
    simpa only [id_eq, one_div] using
      ((((hasDerivAt_id (x : ℂ)).add_const z).sub_const y).clog (hs x)).comp_ofReal
  have heq : (fun x : ℝ => g (x + z) / (x + z - y)) =
      fun x : ℝ => dslope g y (x + z) + g y * ((x : ℂ) + z - y)⁻¹ := by
    funext x
    rw [dslope_of_ne g (sub_ne_zero.mp (slitPlane_ne_zero (hs x))), slope_fun_def_field]
    ring
  rw [heq]
  refine ⟨hi.add (hi'.const_mul _), ?_⟩
  rw [intervalIntegral.integral_add hi (hi'.const_mul _), intervalIntegral.integral_const_mul,
    he, ← neg_sub ((b : ℂ) + z) y]
  by_cases hp : y.im < z.im
  · have h : 0 < ((b : ℂ) + z - y).im := by simpa using sub_pos.mpr hp
    rw [ite_eq_left hp, Complex.log, Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]
    push_cast
    ring
  · have h : ((b : ℂ) + z - y).im < 0 := by simpa using sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hp) hzy)
    rw [ite_eq_right hp, Complex.log, Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]
    push_cast
    ring

private def vForm (f : ℂ → ℂ) (x t : ℝ) := f (vPoint x t) * vTangent t

-- Split at the corner, so only derivatives at nonzero parameters are used.
private theorem vForm_integral_sub {f : ℂ → ℂ} {b a : ℝ}
    (hb : Integrable (vForm f b)) (ha : Integrable (vForm f a))
    (D : ℝ → ℂ) (hc : Continuous D)
    (hd : ∀ t, t ≠ 0 → HasDerivAt D (vForm f a t - vForm f b t) t)
    {A B : ℂ} (hbot : Tendsto (fun t => D (-t)) atTop (𝓝 A)) (htop : Tendsto D atTop (𝓝 B)) :
    (∫ t, vForm f b t) - (∫ t, vForm f a t) = A - B := by
  let H := fun t => vForm f a t - vForm f b t
  have hi : Integrable H := ha.sub hb
  have ht := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have he : (fun R : ℝ => ∫ t in -R..R, H t) =ᶠ[atTop] fun R => D R - D (-R) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h₁ : IntervalIntegrable H volume (-R) 0 := hi.intervalIntegrable
    have h₂ : IntervalIntegrable H volume 0 R := hi.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁
      h₂,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_nonpos.mpr hR) hc.continuousOn
        (fun t ht => hd t ht.2.ne) h₁,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc.continuousOn
        (fun t ht => hd t ht.1.ne') h₂]
    abel
  have hh : (∫ t, H t) = B - A :=
    tendsto_nhds_unique (ht.congr' he) (htop.sub hbot)
  unfold H at hh
  rw [integral_sub ha hb] at hh
  linear_combination -hh

private theorem vPoint_im (x t : ℝ) : (vPoint x t).im = -(Real.sin φ * t) := by
  simp only [vPoint, qLaplaceContour, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_sub, φ]

private theorem log_slope_sub {g : ℂ → ℂ} {z y : ℂ} (hz : z ≠ y) :
    dslope g y z + g y * (z - y)⁻¹ = g z / (z - y) := by
  rw [dslope_of_ne g hz, slope_fun_def_field]
  ring

/-- Replacement deformation for BCF `mukprop`. Move the leftmost V
to the right, crossing a single interaction pole. The logarithms on the
two V's have opposite cuts, so the horizontal integrals differ by the residue. -/
private theorem openV_shift_pole {b a : ℝ} (hba : b ≤ a)
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hstrip : ∀ x ∈ Icc b a, ∀ t, vPoint x t ∈ U)
    {C : ℝ} (hC : ∀ x ∈ Icc b a, ∀ t, ‖g (vPoint x t)‖ ≤ C)
    {y : ℂ} (hy : y ∈ U) (hby : b * Real.tan φ < sectorMargin y)
    (hya : sectorMargin y < a * Real.tan φ)
    (hb : Integrable (vForm (fun w => g w / (w - y)) b))
    (ha : Integrable (vForm (fun w => g w / (w - y)) a)) :
    (∫ t, vForm (fun w => g w / (w - y)) b t) -
      (∫ t, vForm (fun w => g w / (w - y)) a t) = 2 * (Real.pi : ℂ) * I * g y := by
  -- The divided difference removes the singularity throughout the strip.
  let H := fun z : ℂ => ∫ x : ℝ in b..a, dslope g y (x + z)
  have hs (t : ℝ) := horizontal_derivative hba hU
    ((Complex.differentiableOn_dslope (hU.mem_nhds hy)).mpr hg)
    (z := vPoint 0 t) (fun x hx => by rw [vPoint_translate]; exact hstrip x hx t)
  have hH (t : ℝ) : HasDerivAt H (dslope g y (vPoint a t) - dslope g y (vPoint b t))
      (vPoint 0 t) := by
    simpa only [vPoint_translate] using (hs t).2
  -- The two endpoint primitives are regular on their respective rays.
  let L := fun z : ℂ => log (a + z - y) - log (y - (b + z))
  have hL (t : ℝ) : HasDerivAt L ((vPoint a t - y)⁻¹ - (vPoint b t - y)⁻¹) (vPoint 0 t) := by
    have hl := ((hasDerivAt_id (vPoint 0 t)).const_add (a : ℂ)).sub_const y
    have hr := ((hasDerivAt_id (vPoint 0 t)).const_add (b : ℂ)).const_sub y
    have h₁ := hl.clog (by simpa only [id_eq, vPoint_translate] using (vPoint_slit t).2 hya)
    have h₂ := hr.clog (by simpa only [id_eq, vPoint_translate] using (vPoint_slit t).1 hby)
    have hh := h₁.sub h₂
    simp only [id_eq, vPoint_translate, ← neg_sub (vPoint b t) y,
      neg_div_neg_eq, one_div] at hh
    exact hh
  let D := fun t => H (vPoint 0 t) + g y * L (vPoint 0 t)
  have hD (t : ℝ) := (hH t).add ((hL t).const_mul (g y))
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun t =>
    (hD t).continuousAt.comp (vPoint_continuous 0).continuousAt
  let f := fun w => g w / (w - y)
  have hd (t : ℝ) (ht : t ≠ 0) : HasDerivAt D (vForm f a t - vForm f b t) t := by
    have hna := sub_ne_zero.mp (slitPlane_ne_zero ((vPoint_slit t).2 hya))
    have hnb := (sub_ne_zero.mp (slitPlane_ne_zero ((vPoint_slit t).1 hby))).symm
    have he : vForm f a t - vForm f b t =
        (dslope g y (vPoint a t) - dslope g y (vPoint b t) +
          g y * ((vPoint a t - y)⁻¹ - (vPoint b t - y)⁻¹)) * vTangent t := by
      dsimp only [vForm, f]
      rw [← log_slope_sub hna, ← log_slope_sub hnb]
      ring
    rw [he]
    exact (hD t).comp t (vPoint_deriv 0 t ht)
  -- The upper and lower connectors have opposite logarithm jumps.
  let p := (Real.pi : ℂ) * I
  have hlim (u : ℝ → ℝ) (s : ℂ)
      (hu : Tendsto (fun t => |(vPoint 0 (u t)).im - y.im|) atTop atTop)
      (he : ∀ᶠ t in atTop, (if y.im < (vPoint 0 (u t)).im then p else -p) = s) :
      Tendsto (fun t => D (u t)) atTop (𝓝 (g y * s)) := by
    -- Once the segment misses the pole, horizontal_jump supplies both its
    -- integrability and its value. The imaginary gap controls the whole segment.
    have hlim := (tendsto_const_nhds (x := C) |>.div_atTop hu).mul_const |a - b|
    rw [zero_mul] at hlim
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hu.eventually (eventually_gt_atTop 0), he] with t ht he'
    have hj := horizontal_jump (sub_ne_zero.mp (abs_pos.mp ht)) (hs (u t)).1
    have heq : D (u t) - g y * s =
        ∫ x : ℝ in b..a, g (x + vPoint 0 (u t)) / (x + vPoint 0 (u t) - y) := by
      rw [sub_eq_iff_eq_add, ← he']
      simpa only [D, H, L, p, neg_mul] using hj.2
    rw [heq]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hba] at hx
    rw [norm_div, vPoint_translate]
    have h := hC x (Ioc_subset_Icc_self hx) (u t)
    refine div_le_div₀ ((norm_nonneg _).trans h) h ht ?_
    simpa only [Complex.sub_im, vPoint_im] using Complex.abs_im_le_norm (vPoint x (u t) - y)
  have hsin := Real.sin_pos_of_pos_of_lt_pi φ_pos (by linarith [φ_lt_half_pi, Real.pi_pos])
  have hu : Tendsto (fun t => (vPoint 0 (-t)).im - y.im) atTop atTop := by
    simp only [vPoint_im, mul_neg, neg_neg]
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop ((M + y.im) / Real.sin φ)] with t ht
    linarith [(div_le_iff₀ hsin).mp ht]
  have hl : Tendsto (fun t => -((vPoint 0 t).im - y.im)) atTop atTop := by
    simp only [vPoint_im, neg_sub, sub_neg_eq_add]
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop ((M - y.im) / Real.sin φ)] with t ht
    linarith [(div_le_iff₀ hsin).mp ht]
  have hb' := hlim (fun t => -t) p (tendsto_atTop_mono (fun _ => le_abs_self _) hu)
    ((hu.eventually (eventually_gt_atTop 0)).mono fun _ ht => ite_eq_left (sub_pos.mp ht))
  have ha' := hlim id (-p) (tendsto_atTop_mono (fun _ => neg_le_abs _) hl)
    ((hl.eventually (eventually_gt_atTop 0)).mono fun _ ht =>
      ite_eq_right (not_lt.mpr (sub_neg.mp (neg_pos.mp ht)).le))
  rw [vForm_integral_sub hb ha D hc hd hb' ha']
  unfold p
  ring

end
end

section
open Complex Filter MeasureTheory Set
open scoped Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def vBody (N : ℕ) (q : QParameter) (γ : PositiveTime) (z : ℂ) : ℂ :=
  exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z) / (1 - z) ^ (N + 1)

private theorem vPoint_norm (x t : ℝ) : x ≤ ‖vPoint x t‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  simp only [vPoint, qLaplaceContour, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg cos_φ_pos.le (abs_nonneg _))

private theorem vPoint_ne (a : Ioo (0 : ℝ) 1) (t : ℝ) : vPoint a.1 t ≠ 0 :=
  norm_pos_iff.mp (a.2.1.trans_le (vPoint_norm _ _))

-- The strip ends before the pole at 1, uniformly over all its vertices.
private theorem vBody_bound (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Ioo (0 : ℝ) 1) (x t : ℝ) (hx : 0 < x) (hxa : x ≤ a.1) :
    ‖vBody N q γ (vPoint x t)‖ ≤
      Real.exp (-(γ.1 * (1 - q.1) * Real.cos φ) * |t|) / oneGap a.1 ^ (N + 1) := by
  have hgap : oneGap a.1 ≤ ‖1 - vPoint x t‖ := by
    apply le_trans _ (slice_one_gap ⟨x, hx, hxa.trans_lt a.2.2⟩ 2 le_rfl false t)
    unfold oneGap
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hxa _)
      tan_φ_pos.le) (by positivity [tan_φ_pos])
  rw [vBody, norm_div, norm_pow]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (pow_pos (oneGap_pos a) _)
    (pow_le_pow_left₀ (oneGap_pos a).le hgap _)
  rw [norm_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Real.exp_le_exp]
  have hneg := mul_neg_of_pos_of_neg γ.2 (sub_neg.mpr q.2.2)
  simp only [vPoint, qLaplaceContour, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero, φ]
  nlinarith only [mul_neg_of_neg_of_pos hneg hx]

private abbrev vC : ℂ := 2 * (Real.pi : ℂ) * I

private theorem vForm_pole_integrable {U : Set ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g U)
    {x : ℝ} (hx : ∀ t, vPoint x t ∈ U) {C c : ℝ} (hc : 0 < c)
    (hC : ∀ t, ‖g (vPoint x t)‖ ≤ C * Real.exp (-c * |t|))
    {y : ℂ} (hy : sectorMargin y ≠ x * Real.tan φ) :
    Integrable (vForm (fun z => g z / (z - y)) x) := by
  let d := |sectorMargin y - x * Real.tan φ| / (1 + Real.tan φ)
  have hd : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) (by positivity [tan_φ_pos])
  have hgap (t : ℝ) : d ≤ ‖vPoint x t - y‖ := by
    have h₁ := sectorMargin_sub_le y (vPoint x t)
    have h₂ := sectorMargin_sub_le (vPoint x t) y
    rw [norm_sub_rev, ray_margin] at h₁
    rw [ray_margin] at h₂
    unfold d
    rw [div_le_iff₀ (by positivity [tan_φ_pos] : 0 < 1 + Real.tan φ), abs_le]
    constructor <;> linarith
  have hm : Measurable (fun t => g (vPoint x t)) :=
    (continuousOn_univ.mp (hg.comp (vPoint_continuous x).continuousOn (fun t _ => hx t))).measurable
  refine (((integrable_exp_neg_mul_abs c hc).const_mul C).div_const d |>.mul_const 2).mono'
    ((hm.div ((vPoint_continuous x).measurable.sub_const y)).mul
      (measurable_qLaplaceContour 0).snd).aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  have h := (norm_nonneg _).trans (hC t)
  rw [vForm, norm_mul, norm_div]
  exact mul_le_mul (div_le_div₀ h (hC t) hd (hgap t)) (qLaplaceContour_tangent_bound 0 t)
    (norm_nonneg _) (div_nonneg h hd.le)

-- The Lagrange decomposition of Borodin–Corwin `eqnSS`, now applied
-- to the interaction poles between the V's instead of the poles of f.
private theorem vForm_partial_fractions {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (y : ι → ℂ) (hy : Function.Injective y) (g : ℂ → ℂ) (x : ℝ)
    (hx : ∀ j, sectorMargin (y j) ≠ x * Real.tan φ) :
    vForm (fun z => g z / ∏ j, (z - y j)) x = fun t =>
      ∑ j, (∏ l ∈ Finset.univ.erase j, (y j - y l))⁻¹ * vForm (fun z => g z / (z - y j)) x t := by
  funext t
  let z := vPoint x t
  have hn (j : ι) : z - y j ≠ 0 := sub_ne_zero.mpr fun he =>
    hx j (by rw [← he, ray_margin])
  have hone := congrArg (Polynomial.eval z)
    (Lagrange.sum_basis (s := Finset.univ) (v := y) hy.injOn Finset.univ_nonempty)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X] at hone
  conv_lhs => rw [← mul_one (vForm _ _ _), ← hone, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (∏ l ∈ Finset.univ.erase j, (z - y l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => hn l
  simp only [vForm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  unfold z at hc hn ⊢
  field_simp [hn j, hc]

/-- In the replacement for BCF `mukprop`, moving the first remaining V
across finitely many distinct endpoints adds one residue per endpoint.
The exponential bound controls both the rays and the connecting segments. -/
private theorem openV_shift_poles {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {b a : ℝ} (hba : b ≤ a) {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hstrip : ∀ x ∈ Icc b a, ∀ t, vPoint x t ∈ U)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ x ∈ Icc b a, ∀ t, ‖g (vPoint x t)‖ ≤ C * Real.exp (-c * |t|))
    (y : ι → ℂ) (hy : Function.Injective y) (hU' : ∀ j, y j ∈ U)
    (hby : ∀ j, b * Real.tan φ < sectorMargin (y j))
    (hya : ∀ j, sectorMargin (y j) < a * Real.tan φ) :
    let F := vForm (fun z => g z / ∏ j, (z - y j))
    Integrable (F b) ∧ Integrable (F a) ∧
      (∫ t, F b t) - (∫ t, F a t) =
        vC * ∑ j, g (y j) / ∏ l ∈ Finset.univ.erase j, (y j - y l) := by
  intro F
  let A := fun j => (∏ l ∈ Finset.univ.erase j, (y j - y l))⁻¹
  let G := fun j => vForm (fun z => g z / (z - y j))
  have hb := left_mem_Icc.mpr hba
  have ha := right_mem_Icc.mpr hba
  have hib (j : ι) : Integrable (G j b) := vForm_pole_integrable hg.continuousOn
    (hstrip b hb) hc (hbound b hb) (hby j).ne'
  have hia (j : ι) : Integrable (G j a) := vForm_pole_integrable hg.continuousOn
    (hstrip a ha) hc (hbound a ha) (hya j).ne
  have hC' (x : ℝ) (hx : x ∈ Icc b a) (t : ℝ) : ‖g (vPoint x t)‖ ≤ C :=
    (hbound x hx t).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))))
  unfold F
  rw [vForm_partial_fractions y hy g b (fun j => (hby j).ne'),
    vForm_partial_fractions y hy g a (fun j => (hya j).ne)]
  refine ⟨integrable_finsetSum _ (fun j _ => (hib j).const_mul (A j)),
    integrable_finsetSum _ (fun j _ => (hia j).const_mul (A j)), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hib j).const_mul (A j)),
    integral_finsetSum _ (fun j _ => (hia j).const_mul (A j)),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul, ← mul_sub,
    openV_shift_pole hba hU hg hstrip hC' (hU' j) (hby j) (hya j) (hib j) (hia j)]
  unfold vC
  ring

-- A polynomial of degree equal to the number of bases costs half of the exponential decay.
private theorem vString_numerator_bound {ι : Type*} [Fintype ι]
    (N : ℕ) (q : QParameter) (γ : PositiveTime) (b a : Ioo (0 : ℝ) 1) (w : ι → ℂ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x ∈ Icc b.1 a.1, ∀ t,
      ‖vBody N q γ (vPoint x t) / vPoint x t * ∏ j, (vPoint x t - w j)‖ ≤
        C * Real.exp (-c * |t|) := by
  let c := γ.1 * (1 - q.1) * Real.cos φ / 2
  have hc : 0 < c := half_pos (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos)
  let m := Fintype.card ι
  let A := (∏ j, (1 + ‖w j‖)) / (oneGap a.1 ^ (N + 1) * b.1)
  have hA : 0 < A := div_pos (Finset.prod_pos fun _ _ => by positivity)
    (mul_pos (pow_pos (oneGap_pos a) _) b.2.1)
  refine ⟨A * (((m + 1).factorial : ℝ) / c ^ (m + 1) * Real.exp c), c, by positivity, hc, ?_⟩
  intro x hx t
  have hx₀ := b.2.1.trans_le hx.1
  have hz : ‖vPoint x t‖ ≤ 1 + |t| := by
    rw [vPoint, ray_eq_sectorPoint]
    exact sectorPoint_norm_upper _ _ _ ⟨hx₀, hx.2.trans_lt a.2.2⟩ (abs_nonneg _)
  have hp (j : ι) : ‖vPoint x t - w j‖ ≤ (1 + ‖w j‖) * (1 + |t|) := by
    apply (norm_sub_le _ _).trans
    nlinarith only [hz, mul_nonneg (norm_nonneg (w j)) (abs_nonneg t)]
  have he := vBody_bound N q γ a x t hx₀ hx.2
  rw [show γ.1 * (1 - q.1) * Real.cos φ = 2 * c by unfold c; ring] at he
  have hv := div_le_div₀ ((norm_nonneg _).trans he) he b.2.1 (hx.1.trans (vPoint_norm x t))
  rw [norm_mul, norm_div, norm_prod]
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun j _ => hp j)
  refine (mul_le_mul hv hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (div_nonneg ((norm_nonneg _).trans he) b.2.1.le)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  calc
    _ = A * ((1 + |t|) ^ m * Real.exp (-(2 * c) * |t|)) := by unfold A m; ring
    _ ≤ A * ((1 + |t|) ^ (m + 1) * Real.exp (-(2 * c) * |t|)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ m)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left (polynomial_exp_le m hc (abs_nonneg t)) hA.le

private theorem vString_margin (q : QParameter) (a t : ℝ) (n : ℕ) :
    sectorMargin ((q.1 : ℂ) ^ n * vPoint a t) = (q.1 ^ n * a) * Real.tan φ := by
  induction n with
  | zero => simp only [pow_zero, one_mul, vPoint, ray_margin]
  | succ n ih =>
    rw [pow_succ', mul_assoc, sectorMargin_scale q, ih, pow_succ']
    ring

private theorem vString_injective {ι : Type*} (q : QParameter) (a : Ioo (0 : ℝ) 1)
    (n : ι → ℕ) (r : ι → ℝ) (hr : Function.Injective r) :
    Function.Injective fun j => (q.1 : ℂ) ^ n j * vPoint a.1 (r j) := by
  intro i j h
  have he := congrArg sectorMargin h
  simp only [vString_margin] at he
  have hpow := mul_right_cancel₀ a.2.1.ne' (mul_right_cancel₀ tan_φ_pos.ne' he)
  have hn := pow_right_injective₀ q.2.1 q.2.2.ne hpow
  dsimp only at h
  rw [hn] at h
  have hw := mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr q.2.1.ne')) h
  have him := congrArg Complex.im hw
  rw [vPoint_im, vPoint_im, neg_inj] at him
  exact hr (mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi φ_pos
    (by linarith [φ_lt_half_pi, Real.pi_pos])).ne' him)

-- Earlier variables supply bounded analytic factors on the swept strip.
private def VMultiplier (b a : ℝ) (H : ℂ → ℂ) : Prop :=
  Measurable H ∧ (∀ z, sectorMargin z ∈ Icc (b * Real.tan φ) (a * Real.tan φ) → AnalyticAt ℂ H z) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ z, sectorMargin z ∈ Icc (b * Real.tan φ) (a * Real.tan φ) → ‖H z‖ ≤ B

private theorem vMultiplier_one (b a : ℝ) : VMultiplier b a (fun _ => 1) :=
  ⟨measurable_const, fun _ _ => analyticAt_const, 1, one_pos, fun _ _ => norm_one.le⟩

/-- BCF `mukprop`, one step for any nonempty collection of strings.
Move only the new variable. The crossed poles are exactly the contracted
endpoints, and each residue extends one existing string by one point. -/
private theorem openV_shift_weighted {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (N : ℕ) (q : QParameter) (γ : PositiveTime) (b a : Ioo (0 : ℝ) 1)
    (H : ℂ → ℂ) (hH : VMultiplier b.1 a.1 H)
    (n : ι → ℕ) (hn : ∀ j, 0 < n j) (hb : ∀ j, b.1 < q.1 ^ n j * a.1)
    (r : ι → ℝ) (hr : Function.Injective r) :
    let w := fun j => vPoint a.1 (r j)
    let y := fun j => (q.1 : ℂ) ^ n j * w j
    let F := vForm (fun z => (vBody N q γ z * H z) / z * ∏ j, (z - w j) / (z - y j))
    Integrable (F b.1) ∧ Integrable (F a.1) ∧
      (∫ t, F b.1 t) - (∫ t, F a.1 t) =
        vC * ∑ j, (vBody N q γ (y j) * H (y j)) / y j *
          (∏ l, (y j - w l)) / ∏ l ∈ Finset.univ.erase j, (y j - y l) := by
  intro w y F
  let U := {z : ℂ | (z ≠ 0 ∧ z ≠ 1) ∧ AnalyticAt ℂ H z}
  let g := fun z => (vBody N q γ z * H z) / z * ∏ j, (z - w j)
  have hU : IsOpen U := (isOpen_compl_singleton.inter isOpen_compl_singleton).inter (isOpen_analyticAt ℂ H)
  have hg : DifferentiableOn ℂ g U := by
    have hf : DifferentiableOn ℂ (vBody N q γ) U :=
      (by fun_prop : Differentiable ℂ (fun z => exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z))).differentiableOn.div
        (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow _)
        (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz.1.2.symm))
    have hh : DifferentiableOn ℂ H U := fun z hz => hz.2.differentiableAt.differentiableWithinAt
    exact ((hf.mul hh).div differentiableOn_id (fun z hz => hz.1.1)).mul
      (by fun_prop : Differentiable ℂ (fun z => ∏ j, (z - w j))).differentiableOn
  -- The full swept strip avoids both zero and the one-body pole.
  have hu (z : ℂ) (hl : b.1 * Real.tan φ ≤ sectorMargin z)
      (hu : sectorMargin z ≤ a.1 * Real.tan φ) : z ∈ U := by
    refine ⟨⟨?_, ?_⟩, hH.2.1 z ⟨hl, hu⟩⟩
    · rintro rfl
      simp only [sectorMargin, Complex.zero_re, Complex.zero_im, zero_mul, abs_zero, sub_zero] at hl
      exact (mul_pos b.2.1 tan_φ_pos).not_ge hl
    · rintro rfl
      simp only [sectorMargin, Complex.one_re, Complex.one_im, one_mul, abs_zero, sub_zero] at hu
      exact (mul_lt_of_lt_one_left tan_φ_pos a.2.2).not_ge hu
  have hstrip (x : ℝ) (hx : x ∈ Icc b.1 a.1) (s : ℝ) : vPoint x s ∈ U := by
    apply hu <;> rw [ray_margin]
    · exact mul_le_mul_of_nonneg_right hx.1 tan_φ_pos.le
    · exact mul_le_mul_of_nonneg_right hx.2 tan_φ_pos.le
  -- Contraction multiplies the sector margin by the same power of q.
  have hlt (j) : q.1 ^ n j * a.1 < a.1 :=
    mul_lt_of_lt_one_left a.2.1 (pow_lt_one₀ q.2.1.le q.2.2 (hn j).ne')
  have hby (j) : b.1 * Real.tan φ < sectorMargin (y j) := by
    rw [vString_margin]; exact mul_lt_mul_of_pos_right (hb j) tan_φ_pos
  have hya (j) : sectorMargin (y j) < a.1 * Real.tan φ := by
    rw [vString_margin]; exact mul_lt_mul_of_pos_right (hlt j) tan_φ_pos
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨C, c, hC, hc, hbound⟩ := vString_numerator_bound N q γ b a w
  obtain ⟨B, hB, hHB⟩ := hH.2.2
  have hbound' (x : ℝ) (hx : x ∈ Icc b.1 a.1) (s : ℝ) :
      ‖g (vPoint x s)‖ ≤ C * B * Real.exp (-c * |s|) := by
    have hM := hHB (vPoint x s) (by
      rw [ray_margin]
      exact ⟨mul_le_mul_of_nonneg_right hx.1 tan_φ_pos.le, mul_le_mul_of_nonneg_right hx.2 tan_φ_pos.le⟩)
    unfold g
    rw [mul_div_right_comm, mul_right_comm, norm_mul, mul_right_comm C]
    exact mul_le_mul (hbound x hx s) hM (norm_nonneg _) (by positivity)
  have he : F = vForm (fun z => g z / ∏ j, (z - y j)) := by
    simp only [F, g, Finset.prod_div_distrib, mul_div_assoc]
  rw [he]
  exact openV_shift_poles ((hb j).trans (hlt j)).le hU hg hstrip (mul_pos hC hB) hc hbound' y
    (vString_injective q a n r hr) (fun i => hu _ (hby i).le (hya i).le) hby hya

end
end

section
open Complex Filter MeasureTheory Set
open scoped Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private theorem measurable_vBody (N : ℕ) (q : QParameter) (γ : PositiveTime) :
    Measurable (vBody N q γ) :=
  ((measurable_id.const_mul _).cexp).div ((measurable_id.const_sub 1).pow_const _)

private theorem measurable_vForm {f : ℂ → ℂ} (hf : Measurable f) (x : ℝ) :
    Measurable (vForm f x) :=
  (hf.comp (vPoint_continuous x).measurable).mul (measurable_qLaplaceContour 0).snd

private theorem integrable_vBody (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Ioo (0 : ℝ) 1) : Integrable (vForm (vBody N q γ) a.1) := by
  have hi := integrable_exp_neg_mul_abs _ (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos)
  apply ((hi.div_const (oneGap a.1 ^ (N + 1))).mul_const 2).mono'
    (measurable_vForm (measurable_vBody N q γ) _).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    rw [vForm, norm_mul]
    exact mul_le_mul (vBody_bound N q γ a a.1 t a.2.1 le_rfl) (qLaplaceContour_tangent_bound 0 t)
      (norm_nonneg _) ((norm_nonneg _).trans (vBody_bound N q γ a a.1 t a.2.1 le_rfl))

private theorem vC_ne : vC ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

end
end
