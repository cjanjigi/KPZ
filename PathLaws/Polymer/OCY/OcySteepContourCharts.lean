module

public import Mathlib.Analysis.Calculus.MeanValue
public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

open Set
open scoped ComplexConjugate

namespace KPZErgodicity.GridTail

noncomputable section

variable (θ : Ici (1 : ℝ))

local notation "H" => Real.sqrt ((Subtype.val θ) / 2 - 1 / 16)
local notation "T" => Real.arcsin (H / (Subtype.val θ))
local notation "J" => H + (Subtype.val θ) * (Real.pi / 2 - T)
local notation "angle" => (fun r : ℝ => T + (r - H) / (Subtype.val θ))

private theorem steep_theta_pos : 0 < θ.1 := zero_lt_one.trans_le θ.2

private theorem steep_height_sq : H ^ 2 = θ.1 / 2 - 1 / 16 :=
  Real.sq_sqrt (by have hθ := θ.2; change 1 ≤ θ.1 at hθ; linarith)

private theorem steep_height_lt_theta : H < θ.1 := by
  have hθ : 1 ≤ θ.1 := θ.2
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (steep_theta_pos θ).le).mp
  nlinarith only [steep_height_sq θ, mul_nonneg (steep_theta_pos θ).le (sub_nonneg.mpr hθ)]

private theorem steep_angle_nonneg : 0 ≤ T :=
  Real.arcsin_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) (steep_theta_pos θ).le)

/-- BCF `PFeqCwKPZ`. The positive circular piece has nonzero length in the arc-length chart. -/
private theorem bcf_steep_height_lt_join : H < J := by
  have hT : T < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (steep_theta_pos θ)).2 (steep_height_lt_theta θ))
  exact lt_add_of_pos_right _ (mul_pos (steep_theta_pos θ) (sub_pos.mpr hT))

private theorem steep_angle_join : angle J = Real.pi / 2 := by
  dsimp
  field_simp [(steep_theta_pos θ).ne']
  ring

private theorem steep_angle_mem {r : ℝ} (hr : r ∈ Icc H J) :
    angle r ∈ Icc T (Real.pi / 2) := by
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr.1) (steep_theta_pos θ).le), ?_⟩
  rw [← steep_angle_join θ]
  exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hr.2 _) (steep_theta_pos θ).le) _

private theorem steep_junction_sin : θ.1 * Real.sin T = H := by
  have hθ := steep_theta_pos θ
  have hh : 0 ≤ H / θ.1 := div_nonneg (Real.sqrt_nonneg _) hθ.le
  rw [Real.sin_arcsin (by linarith only [hh]) ((div_le_one hθ).2 (steep_height_lt_theta θ).le)]
  field_simp [hθ.ne']

private theorem steep_arc_radius_sq (t : ℝ) :
    θ.1 ^ 2 - (θ.1 * Real.sin t) ^ 2 = (θ.1 * Real.cos t) ^ 2 := by
  linear_combination θ.1 ^ 2 * (Real.sin_sq_add_cos_sq t).symm

private theorem steep_junction_cos : θ.1 * Real.cos T = θ.1 - 1 / 4 := by
  have hθ : 1 ≤ θ.1 := θ.2
  have hcos := mul_nonneg (steep_theta_pos θ).le (Real.cos_arcsin_nonneg (H / θ.1))
  apply (sq_eq_sq₀ hcos (by linarith only [hθ])).mp
  rw [← steep_arc_radius_sq, steep_junction_sin, steep_height_sq]
  ring

/-- BCF `PFeqCwKPZ`. On the closed central piece the chart is vertical. -/
private theorem bcf_steep_chart_center :
    EqOn (bcfSteepChart θ) (fun r => (θ.1 - 1 / 4 : ℝ) + (r : ℂ) * Complex.I) (Icc (-H) H) := by
  intro r hr
  have habs : |r| ≤ H := abs_le.mpr hr
  simp only [bcfSteepChart, ite_eq_left habs]

/-- BCF `PFeqCwKPZ`. On the closed upper circular piece the chart traverses the circle
with affine angle, including its common endpoint with the central segment. -/
private theorem bcf_steep_chart_arc :
    EqOn (bcfSteepChart θ)
      (fun r => (θ.1 : ℂ) * Complex.exp ((angle r : ℝ) * Complex.I)) (Icc H J) := by
  intro r hr
  have hr₀ : 0 ≤ r := (Real.sqrt_nonneg _).trans hr.1
  rcases hr.1.eq_or_lt with he | hlt
  · -- The sine and cosine identify the shared endpoint.
    subst r
    simp only [bcfSteepChart, abs_of_nonneg (Real.sqrt_nonneg _), le_refl, ite_true,
      sub_self, zero_div, add_zero, Complex.exp_ofReal_mul_I, mul_add, ← mul_assoc,
      ← Complex.ofReal_mul, steep_junction_cos, steep_junction_sin]
  · simp only [bcfSteepChart, abs_of_nonneg hr₀, ite_eq_right hlt.not_ge, ite_eq_left hr.2,
      ite_eq_right hr₀.not_gt, one_mul]

/-- BCF `PFeqCwKPZ`. On the closed upper ray the chart uses height increments,
including the endpoint at angle π/2. -/
private theorem bcf_steep_chart_ray :
    EqOn (bcfSteepChart θ)
      (fun r => (J - r : ℝ) + (θ.1 + r - J : ℝ) * Complex.I) (Ici J) := by
  intro r hr
  have hr₀ : 0 ≤ r :=
    (Real.sqrt_nonneg _).trans ((bcf_steep_height_lt_join θ).le.trans hr)
  rcases hr.eq_or_lt with he | hlt
  · subst r
    have harc := bcf_steep_chart_arc θ (show J ∈ Icc H J from
      ⟨(bcf_steep_height_lt_join θ).le, le_rfl⟩)
    simp only [steep_angle_join, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul,
      sub_self, add_sub_cancel_right] at harc ⊢
    exact harc
  · simp only [bcfSteepChart, abs_of_nonneg hr₀,
      ite_eq_right ((bcf_steep_height_lt_join θ).trans hlt).not_ge, ite_eq_right hlt.not_ge,
      ite_eq_right hr₀.not_gt, one_mul]

/-- BCF `PFeqCwKPZ`. Reflection of the parameter conjugates the steep chart. -/
private theorem bcf_steep_chart_neg (r : ℝ) :
    bcfSteepChart θ (-r) = conj (bcfSteepChart θ r) := by
  simp only [bcfSteepChart, abs_neg]
  split
  · simp [map_add, map_mul, Complex.conj_I, map_ofNat]
  have hs : (if -r < 0 then (-1 : ℝ) else 1) = -(if r < 0 then -1 else 1) := by
    rcases lt_trichotomy r 0 with hr | hr | hr
    · simp [hr, (neg_pos.mpr hr).not_gt]
    · subst r
      exact False.elim (‹¬ |(0 : ℝ)| ≤ H› (by simp [Real.sqrt_nonneg]))
    · simp [hr.not_gt, neg_neg_of_pos hr]
  rw [hs]
  split
  · simp [neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, neg_mul]
  · simp [neg_mul, map_add, map_mul, Complex.conj_I, map_ofNat]

private theorem steep_arc_im {r : ℝ} (hr : r ∈ Icc H J) :
    (bcfSteepChart θ r).im = θ.1 * Real.sin (angle r) := by
  rw [bcf_steep_chart_arc θ hr]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- BCF `PFeqCwKPZ`. Nonnegative chart parameters give nonnegative imaginary heights. -/
private theorem bcf_steep_chart_im_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (bcfSteepChart θ r).im := by
  by_cases hh : r ≤ H
  · rw [bcf_steep_chart_center θ ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans hr, hh⟩]
    simpa using hr
  by_cases hj : r ≤ J
  · have hr' : r ∈ Icc H J := ⟨le_of_not_ge hh, hj⟩
    have ht := steep_angle_mem θ hr'
    rw [steep_arc_im θ hr']
    apply mul_nonneg (steep_theta_pos θ).le
    exact Real.sin_nonneg_of_nonneg_of_le_pi ((steep_angle_nonneg θ).trans ht.1)
      (ht.2.trans (by linarith only [Real.pi_pos]))
  · rw [bcf_steep_chart_ray θ (le_of_not_ge hj)]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    linarith only [steep_theta_pos θ, le_of_not_ge hj]

/-- BCF `PFeqCwKPZ`. On the upper half, the arc-length chart agrees with
the imaginary-height graph supplied by `bcf_steepContour_re`. -/
private theorem bcf_steep_chart_eq_contour_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    bcfSteepChart θ r = bcfSteepContour θ (bcfSteepChart θ r).im := by
  have hy := bcf_steep_chart_im_nonneg θ hr
  apply Complex.ext
  · rw [bcf_steepContour_re, abs_of_nonneg hy]
    by_cases hh : r ≤ H
    · rw [bcf_steep_chart_center θ ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans hr, hh⟩]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add, ite_eq_left hh]
    by_cases hj : r ≤ J
    · -- Sine increases from the joining height to θ on the upper arc.
      have hr' : r ∈ Icc H J := ⟨le_of_not_ge hh, hj⟩
      have ht := steep_angle_mem θ hr'
      have ht₀ := (steep_angle_nonneg θ).trans ht.1
      have hp : -(Real.pi / 2) ≤ 0 := by linarith only [Real.pi_pos]
      have hlt : T < angle r :=
        lt_add_of_pos_right _ (div_pos (sub_pos.mpr (lt_of_not_ge hh)) (steep_theta_pos θ))
      have hlo : H < θ.1 * Real.sin (angle r) := by
        calc
          H = θ.1 * Real.sin T := (steep_junction_sin θ).symm
          _ < θ.1 * Real.sin (angle r) := mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
            ⟨hp.trans (steep_angle_nonneg θ), ht.1.trans ht.2⟩ ⟨hp.trans ht₀, ht.2⟩ hlt)
            (steep_theta_pos θ)
      have hhi := mul_le_of_le_one_right (steep_theta_pos θ).le (Real.sin_le_one (angle r))
      have hc := Real.cos_nonneg_of_mem_Icc ⟨hp.trans ht₀, ht.2⟩
      rw [steep_arc_im θ hr', ite_eq_right hlo.not_ge, ite_eq_left hhi, steep_arc_radius_sq,
        Real.sqrt_sq (mul_nonneg (steep_theta_pos θ).le hc), bcf_steep_chart_arc θ hr']
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    · -- The ray decreases in real part by the excess above height θ.
      have hj' := lt_of_not_ge hj
      rw [bcf_steep_chart_ray θ hj'.le]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add]
      rw [ite_eq_right (by linarith only [steep_height_lt_theta θ, hj']), ite_eq_right (by linarith only [hj'])]
      ring
  · simp only [bcfSteepContour, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]

private theorem lipschitzOnWith_of_eqOn {f g : ℝ → ℂ} {s : Set ℝ} (h : EqOn f g s)
    (hg : LipschitzWith 2 g) : LipschitzOnWith 2 f s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [h hx, h hy]
    exact hg.dist_le_mul x y

private theorem lipschitzOnWith_union_at {f : ℝ → ℂ} {s t : Set ℝ} {c : ℝ}
    (hs : s ⊆ Iic c) (ht : t ⊆ Ici c) (hcs : c ∈ s) (hct : c ∈ t)
    (hsl : LipschitzOnWith 2 f s) (htl : LipschitzOnWith 2 f t) :
    LipschitzOnWith 2 f (s ∪ t) := by
  -- Distances in the parameter add across the shared endpoint.
  have cross {x y : ℝ} (hx : x ∈ s) (hy : y ∈ t) :
      dist (f x) (f y) ≤ (2 : ℝ) * dist x y := by
    have hxc : x ≤ c := hs hx
    have hcy : c ≤ y := ht hy
    calc
      dist (f x) (f y) ≤ dist (f x) (f c) + dist (f c) (f y) := dist_triangle _ _ _
      _ ≤ (2 : ℝ) * dist x c + (2 : ℝ) * dist c y :=
        add_le_add (hsl.dist_le_mul x hx c hcs) (htl.dist_le_mul c hct y hy)
      _ = (2 : ℝ) * dist x y := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxc),
          abs_of_nonpos (sub_nonpos.mpr hcy), abs_of_nonpos (sub_nonpos.mpr (hxc.trans hcy))]
        ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hsl.dist_le_mul x hx y hy
  · exact cross hx hy
  · rw [dist_comm (f x), dist_comm x]
    exact cross hy hx
  · exact htl.dist_le_mul x hx y hy

private theorem steep_center_lipschitz :
    LipschitzOnWith 2 (bcfSteepChart θ) (Icc 0 H) := by
  apply lipschitzOnWith_of_eqOn ((bcf_steep_chart_center θ).mono
    (Icc_subset_Icc_left (neg_nonpos.mpr (Real.sqrt_nonneg _))))
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => (θ.1 - 1 / 4 : ℝ) + (x : ℂ) * Complex.I)
      Complex.I r := by
    simpa only [Complex.ofReal_one, one_mul, id_eq] using!
      (((hasDerivAt_id r).ofReal_comp.mul_const Complex.I).const_add ((θ.1 - 1 / 4 : ℝ) : ℂ))
  refine lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt) (fun r => ?_)
  change ‖deriv _ r‖ ≤ (2 : ℝ)
  rw [(hd r).deriv, Complex.norm_I]
  norm_num

private theorem steep_arc_lipschitz :
    LipschitzOnWith 2 (bcfSteepChart θ) (Icc H J) := by
  apply lipschitzOnWith_of_eqOn (bcf_steep_chart_arc θ)
  have hd (r : ℝ) : HasDerivAt
      (fun x => (θ.1 : ℂ) * Complex.exp ((angle x : ℝ) * Complex.I))
      ((θ.1 : ℂ) * (Complex.exp ((angle r : ℝ) * Complex.I) *
        (((1 / θ.1 : ℝ) : ℂ) * Complex.I))) r := by
    have ht : HasDerivAt angle (1 / θ.1) r :=
      (((hasDerivAt_id r).sub_const H).div_const θ.1).const_add T
    exact ((ht.ofReal_comp.mul_const Complex.I).cexp.const_mul (θ.1 : ℂ))
  refine lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt) (fun r => ?_)
  -- The angular derivative contributes 1/θ and the circle contributes θ.
  change ‖deriv _ r‖ ≤ (2 : ℝ)
  rw [(hd r).deriv, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (steep_theta_pos θ).le,
    Real.norm_of_nonneg (div_nonneg zero_le_one (steep_theta_pos θ).le)]
  rw [one_mul, mul_one, mul_one_div_cancel (steep_theta_pos θ).ne']
  norm_num

private theorem steep_ray_lipschitz :
    LipschitzOnWith 2 (bcfSteepChart θ) (Ici J) := by
  apply lipschitzOnWith_of_eqOn (bcf_steep_chart_ray θ)
  have hd (r : ℝ) : HasDerivAt (fun x => (J - x : ℝ) + (θ.1 + x - J : ℝ) * Complex.I)
      ((-1 : ℂ) + Complex.I) r := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, one_mul, Pi.add_apply, id_eq] using!
      (((hasDerivAt_id r).const_sub J).ofReal_comp.add
        ((((hasDerivAt_id r).const_add θ.1).sub_const J).ofReal_comp.mul_const Complex.I))
  refine lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt) (fun r => ?_)
  change ‖deriv _ r‖ ≤ (2 : ℝ)
  rw [(hd r).deriv]
  calc
    ‖(-1 : ℂ) + Complex.I‖ ≤ ‖(-1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
    _ = 2 := by simp; norm_num

/-- The arc-length chart for the central segment, circular arcs, and rays of
BCF `PFeqCwKPZ` has speed at most two. -/
private theorem bcf_steep_chart_lipschitz : LipschitzWith 2 (bcfSteepChart θ) := by
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hJ : H ≤ J := (bcf_steep_height_lt_join θ).le
  have hmid : LipschitzOnWith 2 (bcfSteepChart θ) (Icc 0 H ∪ Icc H J) :=
    lipschitzOnWith_union_at (fun _ hr => hr.2) (fun _ hr => hr.1)
      ⟨hH, le_rfl⟩ ⟨le_rfl, hJ⟩ (steep_center_lipschitz θ) (steep_arc_lipschitz θ)
  have hpos : LipschitzOnWith 2 (bcfSteepChart θ) (Ici 0) := by
    refine (lipschitzOnWith_union_at (c := J)
      (fun _ hr => hr.elim (fun hx => hx.2.trans hJ) (fun hx => hx.2)) (Subset.rfl)
      (Or.inr ⟨hJ, le_rfl⟩) le_rfl hmid (steep_ray_lipschitz θ)).mono ?_
    intro x hx
    by_cases hxh : x ≤ H
    · exact Or.inl (Or.inl ⟨hx, hxh⟩)
    by_cases hxj : x ≤ J
    · exact Or.inl (Or.inr ⟨le_of_not_ge hxh, hxj⟩)
    · exact Or.inr (le_of_not_ge hxj)
  have hneg : LipschitzOnWith 2 (bcfSteepChart θ) (Iic 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h := hpos.dist_le_mul (-x) (neg_nonneg.mpr hx) (-y) (neg_nonneg.mpr hy)
    simpa only [bcf_steep_chart_neg, Complex.dist_conj_conj, dist_neg_neg] using h
  apply lipschitzOnWith_univ.mp
  refine (lipschitzOnWith_union_at (c := 0) (Subset.rfl) (Subset.rfl)
    le_rfl le_rfl hneg hpos).mono ?_
  exact fun x _ => le_total x 0

private theorem homotopy_continuous (b : ℝ) : Continuous (bcfSteepChartHomotopy θ b) := by
  have h := (bcf_steep_chart_lipschitz θ).continuous
  let v : ℝ → ℂ := fun t =>
    (1 - Real.cos (Real.pi / 8) * |t| : ℝ) + (Real.sin (Real.pi / 8) * t : ℝ) * Complex.I
  have hv : Continuous v := by
    dsimp [v]
    fun_prop
  change Continuous (fun r => (1 - (b : ℂ)) *
    v ((bcfSteepChart θ r).im / Real.sin (Real.pi / 8)) + (b : ℂ) * bcfSteepChart θ r)
  fun_prop

private theorem ocy_contour_neg (r : ℝ) :
    (bcfOcyContour (-r)).1 = conj (bcfOcyContour r).1 := by
  simp only [bcfOcyContour, abs_neg, mul_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_mul]

private theorem homotopy_neg (b r : ℝ) :
    bcfSteepChartHomotopy θ b (-r) = conj (bcfSteepChartHomotopy θ b r) := by
  simp only [bcfSteepChartHomotopy, bcf_steep_chart_neg, Complex.conj_im, neg_div,
    ocy_contour_neg, map_add, map_mul, map_sub, map_one, Complex.conj_ofReal]

private theorem homotopy_contDiffOn_of_nonneg {s : Set ℝ} (b : ℝ)
    (hs : s ⊆ Ici 0) (hw : ContDiffOn ℝ 1 (bcfSteepChart θ) s) :
    ContDiffOn ℝ 1 (bcfSteepChartHomotopy θ b) s := by
  -- On the upper half, the original contour is affine in the rescaled height.
  let v : ℝ → ℂ := fun t =>
    (1 - Real.cos (Real.pi / 8) * t : ℝ) + (Real.sin (Real.pi / 8) * t : ℝ) * Complex.I
  have hre : ContDiff ℝ 1 (fun t : ℝ => 1 - Real.cos (Real.pi / 8) * t) := by fun_prop
  have him' : ContDiff ℝ 1 (fun t : ℝ => Real.sin (Real.pi / 8) * t) := by fun_prop
  have hv : ContDiff ℝ 1 v :=
    (Complex.ofRealCLM.contDiff.comp hre).add
      ((Complex.ofRealCLM.contDiff.comp him').mul contDiff_const)
  have hsine : 0 ≤ Real.sin (Real.pi / 8) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith only [Real.pi_pos]
  have him := Complex.imCLM.contDiff.comp_contDiffOn hw
  have ht : ContDiffOn ℝ 1 (fun r => (bcfSteepChart θ r).im / Real.sin (Real.pi / 8)) s :=
    him.div_const _
  have hform : ContDiffOn ℝ 1 (fun r =>
      (1 - (b : ℂ)) * v ((bcfSteepChart θ r).im / Real.sin (Real.pi / 8)) +
        (b : ℂ) * bcfSteepChart θ r) s :=
    (contDiffOn_const.mul (hv.comp_contDiffOn ht)).add (contDiffOn_const.mul hw)
  refine hform.congr ?_
  intro r hr
  have hheight := div_nonneg (bcf_steep_chart_im_nonneg θ (hs hr)) hsine
  simp only [bcfSteepChartHomotopy, bcfOcyContour, v, abs_of_nonneg hheight]

private theorem homotopy_contDiffOn_positive (b x y : ℝ) (hx : 0 ≤ x)
    (hh : H ∉ Ioo x y) (hj : J ∉ Ioo x y) :
    ContDiffOn ℝ 1 (bcfSteepChartHomotopy θ b) (Icc x y) := by
  apply homotopy_contDiffOn_of_nonneg θ b (fun _ hr => hx.trans hr.1)
  rcases not_and_or.mp hh with hleft | hright
  · rcases not_and_or.mp hj with hleft' | hright'
    · have hre : ContDiff ℝ 1 (fun r : ℝ => J - r) := by fun_prop
      have him : ContDiff ℝ 1 (fun r : ℝ => θ.1 + r - J) := by fun_prop
      have h : ContDiff ℝ 1 (fun r => (J - r : ℝ) + (θ.1 + r - J : ℝ) * Complex.I) :=
        (Complex.ofRealCLM.contDiff.comp hre).add
          ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
      exact (h.contDiffOn.congr (bcf_steep_chart_ray θ)).mono
        (fun _ hr => (le_of_not_gt hleft').trans hr.1)
    · have ht : ContDiff ℝ 1 angle := by
        fun_prop
      have h : ContDiff ℝ 1 (fun r => (θ.1 : ℂ) * Complex.exp ((angle r : ℝ) * Complex.I)) :=
        contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp ht).mul contDiff_const).cexp)
      exact (h.contDiffOn.congr (bcf_steep_chart_arc θ)).mono
        (Icc_subset_Icc (le_of_not_gt hleft) (le_of_not_gt hright'))
  · have h : ContDiff ℝ 1 (fun r : ℝ => (θ.1 - 1 / 4 : ℝ) + (r : ℂ) * Complex.I) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact (h.contDiffOn.congr (bcf_steep_chart_center θ)).mono
      (Icc_subset_Icc ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans hx) (le_of_not_gt hright))

private theorem homotopy_contDiffOn_between_cuts (b x y : ℝ)
    (hnj : -J ∉ Ioo x y) (hnh : -H ∉ Ioo x y) (h0 : 0 ∉ Ioo x y)
    (hh : H ∉ Ioo x y) (hj : J ∉ Ioo x y) :
    ContDiffOn ℝ 1 (bcfSteepChartHomotopy θ b) (Icc x y) := by
  rcases not_and_or.mp h0 with hpos | hneg
  · exact homotopy_contDiffOn_positive θ b x y (le_of_not_gt hpos) hh hj
  · -- Reflect lower intervals into the upper half and conjugate their values.
    have reflect {c : ℝ} (hc : -c ∉ Ioo x y) : c ∉ Ioo (-y) (-x) := by
      intro hc'
      exact hc ⟨by linarith only [hc'.2], by linarith only [hc'.1]⟩
    have hp := homotopy_contDiffOn_positive θ b (-y) (-x)
      (neg_nonneg.mpr (le_of_not_gt hneg)) (reflect hnh) (reflect hnj)
    have hn : ContDiff ℝ 1 (fun r : ℝ => -r) := by fun_prop
    have hm : MapsTo (fun r : ℝ => -r) (Icc x y) (Icc (-y) (-x)) :=
      fun _ hr => ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
    refine (Complex.conjCLE.contDiff.comp_contDiffOn (hp.comp hn.contDiffOn hm)).congr ?_
    intro r _
    simp only [Function.comp_apply, Complex.conjCLE_apply, homotopy_neg, Complex.conj_conj]

/-- The common smooth subdivision of the BCF `PFeqCwKPZ` contour pieces
used for the outer homotopy charts in Astra §6. -/
theorem bcf_steep_chart_data (θ : Ici (1 : ℝ)) (l u : ℝ) (hlu : l < u) :
    ∃ (n : ℕ) (a : Fin (n + 2) → ℝ),
      StrictMono a ∧ a 0 = l ∧ a (Fin.last (n + 1)) = u ∧
      (∀ b ∈ Icc (0 : ℝ) 1, Continuous (bcfSteepChartHomotopy θ b)) ∧
      ∀ b ∈ Icc (0 : ℝ) 1, ∀ i : Fin (n + 1),
        ContDiffOn ℝ 1 (bcfSteepChartHomotopy θ b) (Icc (a i.castSucc) (a i.succ)) := by
  classical
  -- Insert exactly the joins inside the interval, including the vertex of the original contour.
  let h := Real.sqrt (θ.1 / 2 - 1 / 16)
  let j := h + θ.1 * (Real.pi / 2 - Real.arcsin (h / θ.1))
  let cuts : Finset ℝ := {-j, -h, 0, h, j}
  let s := insert l (insert u (cuts.filter (· ∈ Ioo l u)))
  have hl : l ∈ s := Finset.mem_insert_self _ _
  have hu : u ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hs : ∀ x ∈ s, x ∈ Icc l u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hlu.le⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hlu.le, le_rfl⟩
    exact Ioo_subset_Icc_self (Finset.mem_filter.mp hx).2
  have hn : 2 ≤ s.card := Finset.Nontrivial.two_le_card ⟨l, hl, u, hu, hlu.ne⟩
  let n := s.card - 2
  have hcard : s.card = n + 2 := by dsimp [n]; omega
  let a := s.orderEmbOfFin hcard
  have ha : StrictMono a := a.strictMono
  have hrange : range a = (s : Set ℝ) := s.range_orderEmbOfFin hcard
  have ha0 : a 0 = l := by
    obtain ⟨k, hk⟩ := hrange.symm ▸ (show l ∈ (s : Set ℝ) from hl)
    exact le_antisymm (hk ▸ ha.monotone (Fin.zero_le k)) (hs _ (s.orderEmbOfFin_mem hcard 0)).1
  have halast : a (Fin.last (n + 1)) = u := by
    obtain ⟨k, hk⟩ := hrange.symm ▸ (show u ∈ (s : Set ℝ) from hu)
    exact le_antisymm (hs _ (s.orderEmbOfFin_mem hcard _)).2
      (hk ▸ ha.monotone (Fin.le_last k))
  refine ⟨n, a, ha, ha0, halast, fun b _ => homotopy_continuous θ b, ?_⟩
  intro b _ i
  -- No listed breakpoint can be strictly between consecutive enumeration indices.
  have hcut (c : ℝ) (hc : c ∈ cuts) : c ∉ Ioo (a i.castSucc) (a i.succ) := by
    intro hc'
    have hcl : l < c := (hs _ (s.orderEmbOfFin_mem hcard _)).1.trans_lt hc'.1
    have hcu : c < u := hc'.2.trans_le (hs _ (s.orderEmbOfFin_mem hcard _)).2
    have hcs : c ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hc, hcl, hcu⟩))
    obtain ⟨k, hk⟩ := hrange.symm ▸ (show c ∈ (s : Set ℝ) from hcs)
    rw [← hk] at hc'
    have h₁ : i.castSucc < k := ha.lt_iff_lt.mp hc'.1
    have h₂ : k < i.succ := ha.lt_iff_lt.mp hc'.2
    exact lt_irrefl _ (Fin.le_of_castSucc_lt_of_succ_lt h₁ h₂)
  exact homotopy_contDiffOn_between_cuts θ b _ _
    (hcut (-j) (by simp [cuts])) (hcut (-h) (by simp [cuts])) (hcut 0 (by simp [cuts]))
    (hcut h (by simp [cuts])) (hcut j (by simp [cuts]))

private theorem steep_contour_neg (y : ℝ) :
    bcfSteepContour θ (-y) = conj (bcfSteepContour θ y) := by
  simp only [bcfSteepContour, abs_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

/-- The unscaled chart derived from the three contour pieces in BCF
`PFeqCwKPZ` covers the steep contour and has speed at most two. -/
theorem bcf_steep_chart_geometry (θ : Ici (1 : ℝ)) :
    (∀ r, bcfSteepChart θ r = bcfSteepContour θ (bcfSteepChart θ r).im) ∧
    (∀ y, ∃ r, (bcfSteepChart θ r).im = y) ∧
    ∀ r, ‖deriv (bcfSteepChart θ) r‖ ≤ 2 := by
  have hLip := bcf_steep_chart_lipschitz θ
  refine ⟨?_, ?_, fun r => norm_deriv_le_of_lipschitz hLip⟩
  · intro r
    rcases le_total 0 r with hr | hr
    · exact bcf_steep_chart_eq_contour_of_nonneg θ hr
    · calc
        bcfSteepChart θ r = conj (bcfSteepChart θ (-r)) := by
          simpa only [neg_neg] using bcf_steep_chart_neg θ (-r)
        _ = conj (bcfSteepContour θ (bcfSteepChart θ (-r)).im) :=
          congrArg (fun z : ℂ => conj z)
            (bcf_steep_chart_eq_contour_of_nonneg θ (neg_nonneg.mpr hr))
        _ = _ := by
          rw [← steep_contour_neg, ← Complex.conj_im, ← bcf_steep_chart_neg, neg_neg]
  · -- The two affine rays extend to arbitrarily large positive and negative heights.
    intro y
    let h := Real.sqrt (θ.1 / 2 - 1 / 16)
    let j := h + θ.1 * (Real.pi / 2 - Real.arcsin (h / θ.1))
    let R := j + |y|
    have hR : R ∈ Ici j := le_add_of_nonneg_right (abs_nonneg _)
    have hR0 : 0 ≤ R :=
      (Real.sqrt_nonneg _).trans ((bcf_steep_height_lt_join θ).le.trans hR)
    have hu : (bcfSteepChart θ R).im = θ.1 + |y| := by
      rw [bcf_steep_chart_ray θ hR]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      dsimp [R]
      ring
    have hl : (bcfSteepChart θ (-R)).im = -(θ.1 + |y|) := by
      rw [bcf_steep_chart_neg, Complex.conj_im, hu]
    have hy : y ∈ Icc (bcfSteepChart θ (-R)).im (bcfSteepChart θ R).im := by
      rw [hl, hu]
      have hθ : 1 ≤ θ.1 := θ.2
      exact ⟨by linarith only [hθ, neg_abs_le y], by linarith only [hθ, le_abs_self y]⟩
    have hc := Complex.continuous_im.comp hLip.continuous
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc
      ((neg_nonpos.mpr hR0).trans hR0) hc.continuousOn hy
    exact ⟨r, hr⟩

end
end KPZErgodicity.GridTail
