module

public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsDefs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-! Contour estimates and pointwise limits for the finite-rank OCY Laplace transform. -/

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped BigOperators Topology

/-- The denominator in BCF `kvvprime` is uniformly separated from zero on
`CaCsdef`. Here `k` is the tangent of the ray angle and the detour height is `k / 4`. -/
theorem bcf_ocy_contour_denominator_bound (k : ℝ) (hk : 0 < k) (v v' s : ℂ)
    (hv : v.re + |v.im| / k = 1) (hv' : v'.re + |v'.im| / k = 1)
    (hs : s.re = 2 - v.re ∨ (1 / 2 ≤ s.re ∧ |s.im| ≤ k / 4)) :
    1 / (4 * (1 + 1 / k)) ≤ ‖v + s - v'‖ := by
  let z := v + s
  -- The vertical rays are to the right of the vertex, and the short detour
  -- stays right of the V by the triangle inequality for its imaginary part.
  have hgap : 1 / 4 ≤ z.re + |z.im| / k - 1 := by
    rcases hs with hvertical | ⟨hre, him⟩
    · have hreal : z.re = 2 := by simp only [z, Complex.add_re, hvertical]; ring
      have himag := div_nonneg (abs_nonneg z.im) hk.le
      linarith only [hreal, himag]
    · have habs : |v.im| - |z.im| ≤ |s.im| := by
        simpa only [z, Complex.add_im, sub_add_cancel_left, abs_neg] using
          (abs_sub_abs_le_abs_sub v.im z.im)
      have hshift : (|v.im| - |z.im|) / k ≤ 1 / 4 := by
        rw [div_le_iff₀ hk]
        linarith only [habs, him]
      rw [sub_div] at hshift
      simp only [z, Complex.add_re]
      linarith only [hv, hre, hshift]
  -- The change in each component is bounded by the complex norm.
  have hre : z.re - v'.re ≤ ‖z - v'‖ := by
    simpa only [Complex.sub_re] using Complex.re_le_norm (z - v')
  have him : |z.im| - |v'.im| ≤ ‖z - v'‖ :=
    (abs_sub_abs_le_abs_sub _ _).trans (by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - v'))
  have hbound : 1 / 4 ≤ (1 + 1 / k) * ‖z - v'‖ := by
    calc
      1 / 4 ≤ z.re + |z.im| / k - 1 := hgap
      _ = (z.re - v'.re) + (|z.im| - |v'.im|) / k := by rw [sub_div, ← hv']; ring
      _ ≤ ‖z - v'‖ + ‖z - v'‖ / k := add_le_add hre (div_le_div_of_nonneg_right him hk.le)
      _ = (1 + 1 / k) * ‖z - v'‖ := by ring
  apply (div_le_iff₀ (show 0 < 4 * (1 + 1 / k) by positivity)).2
  linarith only [hbound]

/-- In BCF `CaCsdef`, the three detour segments stay within the prescribed
real and imaginary bounds, avoid the Mellin poles, and have bounded tangents. -/
theorem bcf_ocy_detour_bounds {R δ t : ℝ} (hR : 1 / 2 ≤ R) (hδ : 0 < δ)
    (ht : t ∈ Ico 0 3) :
    let s := mellinBarnesLine R δ t
    (1 / 2 ≤ s.1.re ∧ s.1.re ≤ R ∧ |s.1.im| ≤ δ) ∧
      (δ ≤ |s.1.im| ∨ s.1.re = 1 / 2) ∧ ‖s.2‖ ≤ R + 2 * δ := by
  obtain ⟨ht₀, ht₃⟩ := ht
  dsimp only [mellinBarnesLine]
  rw [ite_eq_right (not_lt.mpr ht₀)]
  split_ifs with ht₁ ht₂
  · simp [Complex.mul_re, Complex.mul_im, abs_of_pos hδ]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr ht₁.le)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hR) ht₀]
    · rw [show (2 : ℂ)⁻¹ - (R : ℂ) = ((1 / 2 - R : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hR)]
      linarith only [hδ]
  · have hscale : |2 * (t - 1) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [le_of_not_gt ht₁], by linarith only [ht₂]⟩
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      abs_of_pos hδ, hR]
    exact ⟨mul_le_of_le_one_left hδ.le hscale, by linarith only [hR]⟩
  · norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, abs_of_pos hδ,
      Complex.norm_of_nonneg (sub_nonneg.mpr hR)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (le_of_not_gt ht₂))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ 3 - t by linarith only [ht₃])]
    · rw [show (R : ℂ) - (1 / 2 : ℂ) = ((R - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (sub_nonneg.mpr hR)]
      linarith only [hδ]

/-- The Cauchy denominator in BCF `kvvprime` stays uniformly away from zero
on the fixed contours of `CaCsdef`, including on the short detour. -/
theorem bcf_ocy_classical_contour_denominator_bound (r r' t : ℝ) :
    let k := Real.tan (Real.pi / 8)
    let v := (bcfOcyContour r).1
    let v' := (bcfOcyContour r').1
    let s := (mellinBarnesLine (2 - v.re) (k / 4) t).1
    1 / (4 * (1 + 1 / k)) ≤ ‖v + s - v'‖ := by
  intro k v v' s
  let φ := Real.pi / 8
  have hφ : 0 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  have hφ' : φ < Real.pi / 2 := by dsimp only [φ]; linarith [Real.pi_pos]
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hφ hφ'
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  -- Each outer ray satisfies the same linear equation in the absolute height.
  have houter (x : ℝ) :
      (bcfOcyContour x).1.re + |(bcfOcyContour x).1.im| / k = 1 := by
    change ((↑(1 - Real.cos φ * |x|) : ℂ) + ↑(Real.sin φ * x) * Complex.I).re +
      |((↑(1 - Real.cos φ * |x|) : ℂ) + ↑(Real.sin φ * x) * Complex.I).im| / k = 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add, abs_mul, abs_of_pos hsin]
    change 1 - Real.cos φ * |x| + Real.sin φ * |x| / Real.tan φ = 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin.ne', hcos.ne']
    ring
  have hR : 1 / 2 ≤ 2 - v.re := by
    change 1 / 2 ≤ 2 - (bcfOcyContour r).1.re
    have hn := div_nonneg (abs_nonneg (bcfOcyContour r).1.im) hk.le
    linarith only [houter r, hn]
  apply bcf_ocy_contour_denominator_bound k hk v v' s (houter r) (houter r')
  by_cases ht₀ : t < 0
  · exact Or.inl (by simp [s, mellinBarnesLine, ht₀])
  by_cases ht₃ : t < 3
  · have hb := (bcf_ocy_detour_bounds hR (by positivity : 0 < k / 4)
      (show t ∈ Ico 0 3 from ⟨le_of_not_gt ht₀, ht₃⟩)).1
    exact Or.inr ⟨hb.1, hb.2.2⟩
  · exact Or.inl (by simp [s, mellinBarnesLine, ht₀, ht₃,
      show ¬ t < 1 by linarith [le_of_not_gt ht₃], show ¬ t < 2 by linarith [le_of_not_gt ht₃]])

end KPZErgodicity.GridTail
