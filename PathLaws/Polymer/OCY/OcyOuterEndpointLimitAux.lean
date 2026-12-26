module

public import PathLaws.Polymer.OCY.OcyHomotopyKernel
public import PathLaws.Polymer.OCY.OcyClassicalFredholmRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PathLaws.LastPassage.BrownianFredholmConvergence
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

open Filter Function MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology BigOperators Matrix ComplexOrder ComplexConjugate

namespace KPZErgodicity.GridTail

noncomputable section

/-- BCF `CaCsdef` and Astra §6. On the original V, the fixed right-line
detour equals the classical entry after inserting the original outer tangent.
The right shift is `bcf_homotopy_integral_eq_fixed_detour`; the finite height
change is `bcf_truncated_detour_height_independent`. -/
theorem bcf_original_kernel_eq_homotopy (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r')) (r r' : ℝ) :
    let v := bcfOcyContour r
    let w := bcfOcyContour r'
    ∃ h : ∀ z ∈ ({v.1, w.1} : Set ℂ), ∀ z' ∈ ({v.1, w.1} : Set ℂ),
      Integrable (bcfHomotopyIntegrand N τ u θ δ z z'),
      bcfOcyKernel N τ u hC r r' =
        bcfHomotopyKernel N τ u θ δ {v.1, w.1} h v.1 w.1 * v.2 /
          (2 * Real.pi * Complex.I) := by
  intro v w
  let φ := Real.pi / 8
  let k := Real.tan φ
  let d := k / 4
  have hφ : 0 < φ := by dsimp [φ]; linarith only [Real.pi_pos]
  have hφ' : φ < Real.pi / 2 := by dsimp [φ]; linarith only [Real.pi_pos]
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith only [hφ', Real.pi_pos])
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hφ hφ'
  have hd : 0 < d := by dsimp [d]; positivity
  have hmax : max δ d < k / 2 := by
    have htan := Real.lt_tan hφ hφ'
    have hpi := Real.pi_gt_three
    change φ < k at htan
    dsimp only [φ] at htan
    exact max_lt (by linarith only [hδ.2, htan, hpi]) (by dsimp [d]; linarith only [hk])
  -- Both permitted heights keep the left edge of the detour clear of the V.
  have hV (q : ℝ) : (bcfOcyContour q).1.re + |(bcfOcyContour q).1.im| / k = 1 := by
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ, Real.pi_pos], hφ'⟩
    change (((1 - Real.cos φ * |q| : ℝ) : ℂ) + ((Real.sin φ * q : ℝ) : ℂ) * Complex.I).re +
      |(((1 - Real.cos φ * |q| : ℝ) : ℂ) + ((Real.sin φ * q : ℝ) : ℂ) * Complex.I).im| / k = 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add, abs_mul, abs_of_pos hs]
    rw [show k = Real.sin φ / Real.cos φ from Real.tan_eq_sin_div_cos φ]
    field_simp [hs.ne', hc.ne']
    ring
  have hre (q : ℝ) : (bcfOcyContour q).1.re ≤ 1 := by
    linarith only [hV q, div_nonneg (abs_nonneg (bcfOcyContour q).1.im) hk.le]
  have hstrip (q q' : ℝ) (s : ℂ) (hr : 1 / 2 ≤ s.re) (hi : |s.im| ≤ max δ d) :
      (bcfOcyContour q).1 + s - (bcfOcyContour q').1 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have her := congrArg Complex.re he
    have hei := congrArg Complex.im he
    rw [Complex.add_re] at her
    rw [Complex.add_im] at hei
    have hb : |(bcfOcyContour q).1.im| - |(bcfOcyContour q').1.im| ≤ |s.im| := by
      rw [← hei]
      simpa only [sub_add_cancel_left, abs_neg] using
        abs_sub_abs_le_abs_sub (bcfOcyContour q).1.im ((bcfOcyContour q).1.im + s.im)
    have hsmall : (|(bcfOcyContour q).1.im| - |(bcfOcyContour q').1.im|) / k < 1 / 2 :=
      (div_lt_iff₀ hk).2 (by linarith only [hb, hi, hmax])
    rw [sub_div] at hsmall
    linarith only [hV q, hV q', her, hsmall, hr]
  let c : ℂ := 2 * Real.pi * Complex.I
  let R := 2 - v.1.re
  let F (x y : ℝ) := bcfUnparametrizedIntegrand N τ u v.1 w.1 ((x : ℂ) + (y : ℂ) * Complex.I)
  have hR : 1 / 2 < R := by dsimp [R, v]; linarith only [hre r]
  have hline : v.1.re + R = 2 := by dsimp [R]; ring
  have hθ : 1 ≤ θ.1 := θ.2
  have hshift (q q' : ℝ) :=
    bcf_homotopy_integral_eq_fixed_detour N τ u θ δ (2 - (bcfOcyContour q).1.re)
      (bcfOcyContour q).1 (bcfOcyContour q').1 hδ.1
      (by linarith only [hre q]) (by linarith only [hre q, hθ])
      (by linarith only [hre q']) (by linarith only [hre q', hθ])
      (fun s hr hi => hstrip q q' s hr (hi.trans (le_max_left _ _)))
  have h : ∀ z ∈ ({v.1, w.1} : Set ℂ), ∀ z' ∈ ({v.1, w.1} : Set ℂ),
      Integrable (bcfHomotopyIntegrand N τ u θ δ z z') := by
    intro z hz z' hz'
    simp only [mem_insert_iff, mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
    · exact (hshift r r).1
    · exact (hshift r r').1
    · exact (hshift r' r).1
    · exact (hshift r' r').1
  refine ⟨h, ?_⟩
  let T₀ := max δ d
  let D (q : ℝ) :=
    Complex.I * (∫ y in Iic (-q), F R y) - (∫ x in (1 / 2 : ℝ)..R, F x (-q)) +
      Complex.I * (∫ y in (-q)..q, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..R, F x q) +
      Complex.I * (∫ y in Ioi q, F R y)
  let DT (T q : ℝ) :=
    Complex.I * (∫ y in (-T)..(-q), F R y) - (∫ x in (1 / 2 : ℝ)..R, F x (-q)) +
      Complex.I * (∫ y in (-q)..q, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..R, F x q) +
      Complex.I * (∫ y in q..T, F R y)
  have hδd (T : ℝ) (hT : T₀ ≤ T) :=
    bcf_truncated_detour_height_independent N τ u v.1 w.1 R T (min δ d) T₀ hR.le
      (lt_min hδ.1 hd) (min_le_max) hT (by
        intro s hs
        rcases hs with ⟨hr, _⟩ | ⟨hr, hi⟩
        · intro hz
          have he := congrArg Complex.re (sub_eq_zero.mp hz)
          rw [Complex.add_re, hr, hline] at he
          linarith only [hre r', he]
        · exact hstrip r r' s hr.1 (abs_le.mpr hi))
  have hb (q : ℝ) (hq : q ∈ Icc (min δ d) T₀) :
      IntegrableOn (F R) (Iic (-q)) ∧ IntegrableOn (F R) (Ioi q) :=
    bcf_inner_vertical_integrable N τ u v.1 w.1 R q ((lt_min hδ.1 hd).trans_le hq.1)
      (by linarith only [hline, hre r'])
  have hδmem : δ ∈ Icc (min δ d) T₀ := ⟨min_le_left _ _, le_max_left _ _⟩
  have hdmem : d ∈ Icc (min δ d) T₀ := ⟨min_le_right _ _, le_max_right _ _⟩
  -- Send the finite height change to the two improper vertical integrals.
  have hlim (q : ℝ) (hq : q ∈ Icc (min δ d) T₀) :
      Tendsto (fun T => DT T q) atTop (𝓝 (D q)) := by
    have hneg := intervalIntegral_tendsto_integral_Iic (-q) (hb q hq).1 tendsto_neg_atTop_atBot
    have hpos := intervalIntegral_tendsto_integral_Ioi q (hb q hq).2 tendsto_id
    simpa only [DT, D, id_eq] using ((((hneg.const_mul Complex.I).sub tendsto_const_nhds).add
      tendsto_const_nhds).add tendsto_const_nhds).add (hpos.const_mul Complex.I)
  have hD : D δ = D d := by
    apply tendsto_nhds_unique (hlim δ hδmem)
    apply (hlim d hdmem).congr'
    filter_upwards [eventually_ge_atTop T₀] with T hT
    obtain ⟨_, he⟩ := hδd T hT
    change DT T (min δ d) = DT T (max δ d) at he
    rcases le_total δ d with hl | hr
    · rw [min_eq_left hl, max_eq_right hl] at he
      exact he.symm
    · rwa [min_eq_right hr, max_eq_left hr] at he
  obtain ⟨hcomp, _⟩ := hδd T₀ le_rfl
  have hcq := hcomp d hdmem
  obtain ⟨_, hsegments⟩ := bcf_mellinBarnes_integral_segments
    (bcfUnparametrizedIntegrand N τ u v.1 w.1) R d hR hd
    (hb d hdmem).1 (hb d hdmem).2 hcq.2.1.symm
    (by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hcq.2.2.1)
    hcq.2.2.2.1
  have hsegments' : (∫ t, bcfUnparametrizedIntegrand N τ u v.1 w.1 (mellinBarnesLine R d t).1 *
      (mellinBarnesLine R d t).2) = D d := by
    rw [hsegments]
    simp only [D, F, intervalIntegral.integral_symm (a := R) (b := (1 / 2 : ℝ))]
    ring
  have hshift' : (∫ t, bcfHomotopyIntegrand N τ u θ δ v.1 w.1 t) = D δ / c :=
    (hshift r r').2.2.2.2.2.2
  -- The inner normalization is already in the homotopy kernel. The remaining
  -- factor supplies exactly the original oriented outer tangent.
  change (∫ t, bcfOcyIntegrand N τ u r r' t) =
    (∫ t, bcfHomotopyIntegrand N τ u θ δ v.1 w.1 t) * v.2 / c
  rw [hshift', hD, ← hsegments']
  simp only [bcfOcyIntegrand, bcfUnparametrizedIntegrand, v, w, R, d, k, φ]
  rw [integral_div, integral_mul_const]
  ring

/-- The product change of parameter for BCF `eqFredholm`. Apply
`integral_image_eq_integral_abs_det_fderiv_smul` to the coordinatewise map.
The positive Jacobian preserves the orientation. -/
theorem bcf_integral_pi_chart {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (p : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s) (hinj : InjOn p s)
    (hp : ∀ x ∈ s, HasDerivWithinAt p (deriv p x) s x)
    (hn : ∀ x ∈ s, 0 ≤ deriv p x)
    (hf : Integrable f (Measure.pi (fun _ : Fin m => volume.restrict (p '' s)))) :
    let g (x : Fin m → ℝ) := (∏ i, deriv p (x i)) • f (fun i => p (x i))
    Integrable g (Measure.pi (fun _ : Fin m => volume.restrict s)) ∧
      (∫ x, g x ∂(Measure.pi fun _ : Fin m => volume.restrict s)) =
        ∫ x, f x ∂(Measure.pi fun _ : Fin m => volume.restrict (p '' s)) := by
  intro g
  let S : Set (Fin m → ℝ) := univ.pi fun _ => s
  let P (x : Fin m → ℝ) (i : Fin m) := p (x i)
  let A (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (deriv p (x i) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.proj i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => hs
  have hA (x : Fin m → ℝ) (hx : x ∈ S) : HasFDerivWithinAt P (A x) S x := by
    apply hasFDerivWithinAt_pi.mpr
    intro i
    have he := (hp (x i) (mem_univ_pi.mp hx i)).comp_hasFDerivWithinAt
      (f := fun y : Fin m → ℝ => y i)
      (f' := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) (s := S) x
      (hasFDerivAt_apply i x).hasFDerivWithinAt
      (show MapsTo (fun y : Fin m → ℝ => y i) S s from fun y hy => mem_univ_pi.mp hy i)
    have hlin : (deriv p (x i) • ContinuousLinearMap.id ℝ ℝ).comp
        (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) =
        deriv p (x i) • (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) := by
      ext y
      rfl
    exact hlin ▸ he
  have hdet (x : Fin m → ℝ) (hx : x ∈ S) : |(A x).det| = ∏ i, deriv p (x i) := by
    dsimp only [A]
    rw [ContinuousLinearMap.det_pi]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one]
    exact abs_of_nonneg (Finset.prod_nonneg fun i _ => hn (x i) (mem_univ_pi.mp hx i))
  have hP : InjOn P S := fun x hx y hy he => funext fun i =>
    hinj (mem_univ_pi.mp hx i) (mem_univ_pi.mp hy i) (congrFun he i)
  have himage : P '' S = univ.pi fun _ : Fin m => p '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_univ_pi.mpr fun i => ⟨x i, mem_univ_pi.mp hx i, rfl⟩
    · intro hy
      choose x hx he using mem_univ_pi.mp hy
      exact ⟨x, mem_univ_pi.mpr hx, funext he⟩
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  change IntegrableOn g S volume ∧ (∫ x in S, g x) = ∫ x in _, f x
  rw [← himage]
  have hfa : IntegrableOn f (P '' S) volume := by
    rw [himage, IntegrableOn]
    change Integrable f ((Measure.pi fun _ : Fin m => volume).restrict (univ.pi fun _ => p '' s))
    rwa [Measure.restrict_pi_pi]
  have hEq : (fun x => |(A x).det| • f (P x)) =ᵐ[volume.restrict S] g := by
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [hdet x hx]
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hA hP f).mp hfa).congr
    hEq, ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hA hP f, integral_congr_ae hEq]

private theorem norm_det_le_of_norm_entries_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ (Real.sqrt m) ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    -- Apply the Gram spectrum argument in `PathLaws.sq_det_le_pow_of_abs_entries_le`.
    let G := Aᴴ * A
    have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    let z := hG.isHermitian.eigenvalues
    have hz : ∀ i, 0 ≤ z i := hG.eigenvalues_nonneg
    have hdet : ‖A.det‖ ^ 2 = ∏ i, z i := by
      have h : G.det = ∏ i, (z i : ℂ) := hG.isHermitian.det_eq_prod_eigenvalues
      rw [show G.det = A.det * (starRingEnd ℂ) A.det by
        simp [G, Matrix.det_mul, mul_comm],
        Complex.mul_conj', ← Complex.ofReal_prod, ← Complex.ofReal_pow] at h
      exact Complex.ofReal_injective h
    have htrace : ∑ i, z i ≤ (n + 1 : ℝ) ^ 2 := by
      have h : G.trace = ∑ i, (z i : ℂ) := hG.isHermitian.trace_eq_sum_eigenvalues
      rw [← Complex.ofReal_sum] at h
      rw [← Complex.ofReal_re (∑ i, z i), ← h]
      unfold G
      have hnorm (w : ℂ) : star w * w = (‖w‖ ^ 2 : ℝ) := by
        rw [mul_comm]
        simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' w
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hnorm, ← Complex.ofReal_sum, Complex.ofReal_re]
      calc
        _ ≤ ∑ _i : Fin (n+1), ∑ _j : Fin (n+1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA j i) 2
        _ = (n + 1 : ℝ) ^ 2 := by simp [pow_two, mul_add]
    have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin (n+1) => 1) z
      (by simp) (by simp; positivity) (fun i _ => hz i)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hmean : (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ n + 1 := by
      refine (show (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ (∑ i, z i) / (n + 1) by
        simpa [div_eq_mul_inv, mul_comm] using ham).trans ((div_le_iff₀ hn).2 ?_)
      simpa only [pow_two] using htrace
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hz i) _) hmean (n+1)
    rw [← Real.rpow_mul_natCast (Finset.prod_nonneg fun i _ => hz i)] at hpow
    have hsq : ‖A.det‖ ^ 2 ≤ (n + 1 : ℝ) ^ (n+1) := by
      simpa [← hdet, hn.ne'] using hpow
    apply le_of_not_gt
    intro h
    have hlt := pow_lt_pow_left₀ h (by positivity) (show 2 ≠ 0 by decide)
    rw [← pow_mul, mul_comm (n+1) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_succ] at hlt
    exact (not_lt_of_ge hsq) hlt

/-- The complex Hadamard estimate for BCF `eq7.2` with one weight per row.
The proof uses the Gram determinant calculation in `ComplexFredholmSeries`. -/
theorem bcf_norm_det_le_of_row_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (g : Fin m → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ g i) :
    ‖A.det‖ ≤ (Real.sqrt m) ^ m * ∏ i, g i := by
  have hg (i : Fin m) : 0 ≤ g i := (norm_nonneg _).trans (hb i i)
  by_cases hz : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => norm_le_zero_iff.mp (hi ▸ hb i j)),
      norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hg j)
  · have hp (i : Fin m) : 0 < g i := lt_of_le_of_ne (hg i) (fun h => hz ⟨i, h.symm⟩)
    let B : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => A i j / (g i : ℂ)
    have hB (i j : Fin m) : ‖B i j‖ ≤ 1 := by
      change ‖A i j / (g i : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hg i), div_le_iff₀ (hp i), one_mul]
      exact hb i j
    have hA : A = Matrix.diagonal (fun i => (g i : ℂ)) * B := by
      ext i j
      rw [Matrix.diagonal_mul]
      change A i j = (g i : ℂ) * (A i j / (g i : ℂ))
      field_simp [(hp i).ne']
    rw [hA, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (hg _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_det_le_of_norm_entries_le_one B hB)
      (Finset.prod_nonneg fun i _ => hg i)


/-- The imaginary height of BCF `PFeqCwKPZ` increases strictly from the lower
ray to the upper ray, in the chart of `bcf_steep_chart_geometry`. -/
theorem bcf_steep_chart_height_strictMono (θ : Ici (1 : ℝ)) :
    StrictMono (fun r => (bcfSteepChart θ r).im) := by
  let f (r : ℝ) := (bcfSteepChart θ r).im
  let h := Real.sqrt (θ.1 / 2 - 1 / 16)
  let t := Real.arcsin (h / θ.1)
  let j := h + θ.1 * (Real.pi / 2 - t)
  let α (r : ℝ) := t + (r - h) / θ.1
  have hθ : 1 ≤ θ.1 := θ.2
  have hp : 0 < θ.1 := by linarith only [hθ]
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hsq : h ^ 2 = θ.1 / 2 - 1 / 16 := Real.sq_sqrt (by linarith only [hθ])
  have hlt : h < θ.1 := by
    apply (sq_lt_sq₀ hh hp.le).mp
    nlinarith only [hsq, mul_nonneg hp.le (sub_nonneg.mpr hθ)]
  have ht0 : 0 ≤ t := Real.arcsin_nonneg.mpr (div_nonneg hh hp.le)
  have ht1 : t < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hp).mpr hlt)
  have hj : h < j := lt_add_of_pos_right _ (mul_pos hp (sub_pos.mpr ht1))
  have hαj : α j = Real.pi / 2 := by dsimp [α, j]; field_simp [hp.ne']; ring
  have hα : StrictMono α := fun x y hxy =>
    add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_right hxy h) hp) t
  have hsin : θ.1 * Real.sin t = h := by
    dsimp only [t]
    rw [Real.sin_arcsin (by linarith only [div_nonneg hh hp.le] : -1 ≤ h / θ.1)
      ((div_le_one hp).mpr hlt.le)]
    field_simp [hp.ne']
  have hcenter (r : ℝ) (hr : r ∈ Icc 0 h) : f r = r := by
    have hr₀ : 0 ≤ r := hr.1
    have hr₁ : r ≤ h := hr.2
    simp only [f, bcfSteepChart, abs_of_nonneg hr₀]
    rw [ite_eq_left hr₁]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have harc (r : ℝ) (hr : r ∈ Icc h j) : f r = θ.1 * Real.sin (α r) := by
    have hr0 := hh.trans hr.1
    rcases hr.1.eq_or_lt with he | he
    · rw [← he, hcenter h ⟨hh, le_rfl⟩]
      simpa only [α, sub_self, zero_div, add_zero] using hsin.symm
    · have hb : r ≤ j := hr.2
      simp only [f, bcfSteepChart, abs_of_nonneg hr0]
      rw [ite_eq_right he.not_ge, ite_eq_left hb]
      simp only [ite_eq_right hr0.not_gt, one_mul, α, t, h, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hray (r : ℝ) (hr : r ∈ Ici j) : f r = θ.1 + r - j := by
    rcases hr.eq_or_lt with he | he
    · rw [← he, harc j ⟨hj.le, le_rfl⟩, hαj, Real.sin_pi_div_two, mul_one, add_sub_cancel_right]
    · have hr0 := hh.trans (hj.le.trans hr)
      simp only [f, bcfSteepChart, abs_of_nonneg hr0, ite_eq_right (hj.trans he).not_ge,
        ite_eq_right he.not_ge, ite_eq_right hr0.not_gt, one_mul, Complex.add_im,
        Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, j, t, h]
  have hm₀ : StrictMonoOn f (Icc 0 h) := fun x hx y hy hxy => by
    rwa [hcenter x hx, hcenter y hy]
  have hm₁ : StrictMonoOn f (Icc h j) := by
    have hmaps (r : ℝ) (hr : r ∈ Icc h j) : α r ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hstart : α h = t := by simp [α]
      exact ⟨(by linarith only [Real.pi_pos, ht0, hstart] : -(Real.pi / 2) ≤ α h)
        |>.trans (hα.monotone hr.1), hαj ▸ hα.monotone hr.2⟩
    intro x hx y hy hxy
    rw [harc x hx, harc y hy]
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin (hmaps x hx) (hmaps y hy) (hα hxy)) hp
  have hm₂ : StrictMonoOn f (Ici j) := fun x hx y hy hxy => by
    rw [hray x hx, hray y hy]
    linarith only [hxy]
  have hm : StrictMonoOn f (Ici 0) := by
    have hmid := hm₀.union hm₁ (isGreatest_Icc hh) (isLeast_Icc hj.le)
    have hunion : Icc (0 : ℝ) h ∪ Icc h j = Icc 0 j := Icc_union_Icc_eq_Icc hh hj.le
    rw [hunion] at hmid
    have hwhole := hmid.union hm₂ (isGreatest_Icc (hh.trans hj.le)) isLeast_Ici
    rwa [Icc_union_Ici_eq_Ici (hh.trans hj.le)] at hwhole
  have hneg (r : ℝ) :
      bcfSteepChart θ (-r) = conj (bcfSteepChart θ r) := by
    simp only [bcfSteepChart, abs_neg]
    split
    · simp [map_add, map_mul, Complex.conj_I, map_ofNat]
    have hs : (if -r < 0 then (-1 : ℝ) else 1) = -(if r < 0 then -1 else 1) := by
      rcases lt_trichotomy r 0 with hr | hr | hr
      · simp [hr, (neg_pos.mpr hr).not_gt]
      · subst r
        exact False.elim (‹¬ |(0 : ℝ)| ≤ Real.sqrt (θ.1 / 2 - 1 / 16)› (by simp [Real.sqrt_nonneg]))
      · simp [hr.not_gt, neg_neg_of_pos hr]
    rw [hs]
    split
    · simp [neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, neg_mul]
    · simp [neg_mul, map_add, map_mul, Complex.conj_I, map_ofNat]
  have hn (r : ℝ) : f (-r) = -f r := by
    simpa only [f, Complex.conj_im] using congrArg Complex.im (hneg r)
  refine (show StrictMonoOn f (Iic 0) from fun x hx y hy hxy => ?_).Iic_union_Ici hm
  have he := hm (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)
  rw [show f (-x) = -f x from hn x, show f (-y) = -f y from hn y] at he
  exact neg_lt_neg_iff.mp he

/-- In BCF `eqFredholm`, one tangent factor per row contributes their product to the determinant. -/
theorem bcf_det_weight_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → ℂ) :
    (Matrix.of fun i j => A i j * w i).det = A.det * ∏ i, w i := by
  have he : (Matrix.of fun i j => A i j * w i) = Matrix.diagonal w * A := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private theorem original_contour_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x => (bcfOcyContour x).1) (bcfOcyContour r).2 r := by
  let φ := Real.pi / 8
  have hw (a : ℝ) :
      HasDerivAt (fun x : ℝ => ((1 + a * x : ℝ) : ℂ) +
        ((Real.sin φ * x : ℝ) : ℂ) * Complex.I) ((a : ℂ) + (Real.sin φ : ℂ) * Complex.I) r := by
    have hlin (b : ℝ) : HasDerivAt (fun x : ℝ => b * x) b r := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul b
    exact (((hlin a).const_add 1).ofReal_comp).add ((hlin (Real.sin φ)).ofReal_comp.mul_const Complex.I)
  rcases lt_or_gt_of_ne hr with hn | hp
  · have hh : (bcfOcyContour r).2 = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      simp [bcfOcyContour, hn, φ]
    rw [hh]
    apply (hw (Real.cos φ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with x hx
    simp only [bcfOcyContour, φ, abs_of_neg hx, mul_neg, sub_neg_eq_add]
  · have hh : (bcfOcyContour r).2 = -(Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      simp [bcfOcyContour, not_lt.mpr hp.le, φ]
    rw [hh, ← Complex.ofReal_neg]
    apply (hw (-Real.cos φ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with x hx
    simp only [bcfOcyContour, φ, abs_of_pos hx, neg_mul, sub_eq_add_neg]

/-- The original BCF `CaCsdef` parameter yields the same coefficients as
the initial chart in Astra §6, using the entries in
`bcf_original_kernel_eq_homotopy` and the Jacobian in `bcf_integral_pi_chart`. -/
theorem bcf_initial_chart_coefficient (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'))
    (U : Set ℂ) (h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'))
    (hLip : LipschitzWith 2 (bcfSteepChart θ)) (m : ℕ) :
    let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
    let F := fredholmIntegrand
      (contourFredholmKernel (bcfHomotopyKernel N τ u θ δ U h) (bcfSteepChartHomotopy θ 0)) m
    let G := fredholmIntegrand (bcfOcyKernel N τ u hC) m
    Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  intro μ F G
  let σ := Real.sin (Real.pi / 8)
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  let p (r : ℝ) := (bcfSteepChart θ r).im / σ
  have hγ : bcfSteepChartHomotopy θ 0 = fun r => (bcfOcyContour (p r)).1 := by
    funext r
    simp [bcfSteepChartHomotopy, p, σ]
  have hp : StrictMono p := fun x y hxy =>
    div_lt_div_of_pos_right (bcf_steep_chart_height_strictMono θ hxy) hσ
  have hsurj : Surjective p := by
    intro y
    obtain ⟨r, hr⟩ := (bcf_steep_chart_geometry θ).2.1 (y * σ)
    exact ⟨r, by dsimp [p]; rw [hr, mul_div_cancel_right₀ _ hσ.ne']⟩
  have hpLip : LipschitzWith ((2 / σ : ℝ).toNNReal) p := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    dsimp only [p]
    rw [← sub_div, abs_div, abs_of_pos hσ]
    have hb := (Complex.abs_im_le_norm (bcfSteepChart θ x - bcfSteepChart θ y)).trans
      (by simpa only [dist_eq_norm, NNReal.coe_ofNat] using hLip.dist_le_mul x y)
    rw [Complex.sub_im] at hb
    exact (div_le_div_of_nonneg_right hb hσ.le).trans_eq (by rw [Real.dist_eq, Real.norm_eq_abs]; ring)
  let S := {r : ℝ | DifferentiableAt ℝ p r ∧ p r ≠ 0}
  have hS : MeasurableSet S :=
    (measurableSet_of_differentiableAt ℝ p).inter
      (hpLip.continuous.measurable (measurableSet_singleton 0)).compl
  obtain ⟨r₀, hr₀⟩ := hsurj 0
  have hSfull : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ S := by
    filter_upwards [hpLip.ae_differentiableAt_real, Measure.ae_ne volume r₀] with r hd hn
    exact ⟨hd, fun h => hn (hp.injective (h.trans hr₀.symm))⟩
  have hSf : volume.restrict S = (volume : Measure ℝ) := Measure.restrict_eq_self_of_ae_mem hSfull
  have hpf : volume.restrict (p '' S) = (volume : Measure ℝ) := by
    apply Measure.restrict_eq_self_of_ae_mem
    change p '' S ∈ ae (volume : Measure ℝ)
    rw [← compl_compl (p '' S), compl_mem_ae_iff]
    rw [← image_compl_eq ⟨hp.injective, hsurj⟩]
    have he := hpLip.hausdorffMeasure_image_le (d := 1) zero_le_one Sᶜ
    have hn : (volume : Measure ℝ) Sᶜ = 0 := compl_mem_ae_iff.mp (by
      simpa only [compl_compl] using (show Sᶜᶜ ∈ ae (volume : Measure ℝ) by
        rw [compl_compl]; exact hSfull))
    rw [hausdorffMeasure_real, hn, mul_zero] at he
    exact le_antisymm he bot_le
  have hG : Integrable G μ := (bcf_ocy_fredholm_series N τ u).integrable m
  have hsub := bcf_integral_pi_chart G p S hS hp.injective.injOn
    (fun x hx => hx.1.hasDerivAt.hasDerivWithinAt) (fun _ _ => hp.monotone.deriv_nonneg)
    (by simp_rw [hpf]; exact hG)
  simp_rw [hpf, hSf] at hsub
  have he : F =ᵐ[μ] fun x : Fin m → ℝ => (∏ i, deriv p (x i)) • G (fun i => p (x i)) := by
    have hgood : ∀ᵐ x : Fin m → ℝ ∂μ, ∀ i, x i ∈ S :=
      eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually hSfull
    filter_upwards [hgood] with x hx
    have hd (i : Fin m) : deriv (bcfSteepChartHomotopy θ 0) (x i) =
        ((deriv p (x i) : ℝ) : ℂ) * (bcfOcyContour (p (x i))).2 := by
      rw [hγ]
      simpa only [Complex.real_smul, Function.comp_def] using
        ((original_contour_deriv (hx i).2).scomp (x i) (hx i).1.hasDerivAt).deriv
    have hentry (i j : Fin m) :
        contourFredholmKernel (bcfHomotopyKernel N τ u θ δ U h) (bcfSteepChartHomotopy θ 0) (x i) (x j) =
          bcfOcyKernel N τ u hC (p (x i)) (p (x j)) * ((deriv p (x i) : ℝ) : ℂ) := by
      obtain ⟨_, hrow⟩ := bcf_original_kernel_eq_homotopy N τ u θ δ hδ hC (p (x i)) (p (x j))
      have hr : bcfOcyKernel N τ u hC (p (x i)) (p (x j)) =
          bcfHomotopyKernel N τ u θ δ U h (bcfOcyContour (p (x i))).1
            (bcfOcyContour (p (x j))).1 * (bcfOcyContour (p (x i))).2 /
              (2 * Real.pi * Complex.I) := hrow
      rw [contourFredholmKernel, hd, hγ, hr]
      ring
    simp only [F, G, fredholmIntegrand, hentry, Complex.real_smul, Complex.ofReal_prod]
    rw [mul_comm]
    exact bcf_det_weight_rows _ _
  exact ⟨hsub.1.congr he.symm, hG, (integral_congr_ae he).trans hsub.2⟩

/-- The endpoint estimate in Astra §6 follows from the ray formula
`bcf_ray_connector_length` at the two cutoff heights. -/
theorem bcf_homotopy_connector_bound (θ : Ici (1 : ℝ)) :
    ∃ B ≥ (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ a b : ℝ, ∀ r ∈ ({-R, R} : Set ℝ),
      dist (bcfSteepChartHomotopy θ b r) (bcfSteepChartHomotopy θ a r) ≤
        B * (1 + R) * |b - a| := by
  let h := Real.sqrt (θ.1 / 2 - 1 / 16)
  let j := h + θ.1 * (Real.pi / 2 - Real.arcsin (h / θ.1))
  let L := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
  let B := |θ.1 - 1| + |L - 1| * (|θ.1| + |j| + 1)
  let R₀ := max h |j| + 1
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨B, by dsimp only [B]; positivity, R₀, hR₀, fun R hR a b r hr => ?_⟩
  have hRpos := hR₀.trans_le hR
  have hrR : |r| = R := by
    rcases mem_insert_iff.mp hr with he | he
    · rw [he, abs_neg, abs_of_pos hRpos]
    · rw [mem_singleton_iff.mp he, abs_of_pos hRpos]
  have hh : ¬ |r| ≤ h := by rw [hrR]; dsimp only [R₀] at hR; linarith only [hR, le_max_left h |j|]
  have hj : ¬ |r| ≤ j := by
    rw [hrR]
    dsimp only [R₀] at hR
    linarith only [hR, le_max_right h |j|, le_abs_self j]
  let y := (bcfSteepChart θ r).im
  have hy : |y| = θ.1 + R - j := by
    have hθ : 1 ≤ θ.1 := θ.2
    change |(bcfSteepChart θ r).im| = _
    simp only [bcfSteepChart]
    rw [ite_eq_right hh, ite_eq_right hj]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, abs_mul, hrR]
    have hjR : j < R := hrR ▸ lt_of_not_ge hj
    have hpos : 0 < θ.1 + R - j := by linarith only [hθ, hjR]
    rw [show |(if r < 0 then -1 else 1 : ℝ)| = 1 by split_ifs <;> norm_num, one_mul,
      abs_of_pos hpos]
  have hyθ : θ.1 ≤ |y| := by rw [hy]; linarith only [hrR ▸ lt_of_not_ge hj]
  simp only [dist_eq_norm, bcf_steep_chart_homotopy_eq_cutoff]
  change ‖bcfCutoffHomotopy θ b y - bcfCutoffHomotopy θ a y‖ ≤ _
  rw [bcf_ray_connector_length θ y a b hyθ, mul_comm |b - a|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  change abs (θ.1 - 1 + (L - 1) * |y|) ≤ _
  have hy' : |y| ≤ (|θ.1| + |j| + 1) * (1 + R) := by
    rw [hy]
    nlinarith only [le_abs_self θ.1, neg_abs_le j, hRpos.le,
      mul_nonneg hRpos.le (abs_nonneg θ.1), mul_nonneg hRpos.le (abs_nonneg j)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_abs]
  dsimp only [B]
  rw [add_mul, mul_assoc]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hRpos]))
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))

/-- BCF `exponentialdecaycutoff` and `eq7.2`. The integrable product
majorant for the determinant gives coefficient convergence by dominated convergence. -/
theorem bcf_cutoff_coefficients_tendsto {m : ℕ} (K : ℝ → ℝ → ℂ) (g : ℝ → ℝ)
    (hg : Integrable g) (hrow : ∀ x y, ‖K x y‖ ≤ g x)
    (hF : Integrable (fredholmIntegrand K m) (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) :
    Tendsto (fun R : ℝ => ∫ x, fredholmIntegrand K m x
        ∂(Measure.pi fun _ : Fin m => volume.restrict (Icc (-R) R)))
      atTop (𝓝 (∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)))) := by
  let F := fredholmIntegrand K m
  let S (R : ℝ) : Set (Fin m → ℝ) := univ.pi fun _ => Icc (-R) R
  have hS (R : ℝ) : MeasurableSet (S R) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have heq (R : ℝ) : (∫ x, F x ∂(Measure.pi fun _ : Fin m => volume.restrict (Icc (-R) R))) =
      ∫ x, (S R).indicator F x ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) := by
    rw [integral_indicator (hS R), Measure.restrict_pi_pi]
  change Tendsto (fun R : ℝ => ∫ x, F x ∂(Measure.pi fun _ : Fin m => volume.restrict (Icc (-R) R))) _ _
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : Fin m → ℝ => (Real.sqrt m) ^ m * ∏ i, g (x i))
    (Eventually.of_forall fun R => hF.aestronglyMeasurable.indicator (hS R))
    (Eventually.of_forall fun R => Eventually.of_forall fun x =>
      (norm_indicator_le_norm_self F x).trans
        (bcf_norm_det_le_of_row_bound (Matrix.of fun i j => K (x i) (x j)) _
          (fun i j => hrow (x i) (x j))))
    ((Integrable.fintype_prod fun _ => hg).const_mul _)
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  have hR (i : Fin m) : ∀ᶠ R : ℝ in atTop, |x i| ≤ R := eventually_ge_atTop _
  filter_upwards [eventually_all.mpr hR] with R hR
  exact (indicator_of_mem (show x ∈ S R from mem_univ_pi.mpr fun i => abs_le.mp (hR i)) F).symm

end
end KPZErgodicity.GridTail
