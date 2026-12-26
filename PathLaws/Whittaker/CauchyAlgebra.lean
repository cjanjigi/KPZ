module

public import PathLaws.Whittaker.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

open scoped BigOperators

namespace PathLaws.Whittaker

noncomputable section

private theorem prod_rows_castSucc {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ j, ∏ k, f j k) =
      (∏ j : Fin n, ∏ k : Fin n, f j.castSucc k.castSucc) *
        (∏ j : Fin n, f j.castSucc (Fin.last n)) *
        (∏ k : Fin n, f (Fin.last n) k.castSucc) *
        f (Fin.last n) (Fin.last n) := by
  rw [Fin.prod_univ_castSucc]
  simp_rw [Fin.prod_univ_castSucc (fun k => f _ k)]
  simp only [Finset.prod_mul_distrib, mul_assoc]

private theorem prod_differences_castSucc {n : ℕ} (x : Fin (n + 1) → ℂ) :
    (∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (x k - x j)) =
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (j < ·), (x k.castSucc - x j.castSucc)) *
        ∏ j : Fin n, (x (Fin.last n) - x j.castSucc) := by
  simp only [Finset.prod_filter]
  rw [prod_rows_castSucc]
  simp [Fin.castSucc_lt_last, not_lt_of_ge (Fin.le_last _)]

private theorem det_cauchy_add {n : ℕ} (x y : Fin n → ℂ) (hxy : ∀ j k, x j + y k ≠ 0) :
    (Matrix.of fun j k => (x j + y k)⁻¹).det =
      ((∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (x k - x j)) *
        (∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (y k - y j))) /
          ∏ j, ∏ k, (x j + y k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let xl := x (Fin.last n)
    let yl := y (Fin.last n)
    let A : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun j k => (x j.castSucc + y k.castSucc)⁻¹
    let B : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun j _ => (x j.castSucc + yl)⁻¹
    let C : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ k => (xl + y k.castSucc)⁻¹
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => (xl + yl)⁻¹
    let row : Fin n → ℂ := fun j => (xl - x j.castSucc) / (x j.castSucc + yl)
    let col : Fin n → ℂ := fun k => (yl - y k.castSucc) / (xl + y k.castSucc)
    -- Isolate the last row and column to use the last Cauchy entry as a pivot.
    have hblock :
        (Matrix.of fun j k => (x j + y k)⁻¹).submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks A B C D := by
      have hlast (i : Fin 1) :
          (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) (Sum.inr i) = Fin.last n := by
        rw [Subsingleton.elim i 0]
        rfl
      ext (i | i) (j | j)
      · rfl
      · rw [Matrix.submatrix_apply, hlast]
        rfl
      · rw [Matrix.submatrix_apply, hlast]
        rfl
      · simp [D, Matrix.submatrix_apply, hlast, xl, yl, Subsingleton.elim i j]
    have hpivot : D.det = (xl + yl)⁻¹ := by simp [D]
    let _ : Invertible D :=
      Matrix.invertibleOfIsUnitDet D
        (isUnit_iff_ne_zero.mpr (hpivot ▸ inv_ne_zero (hxy (Fin.last n) (Fin.last n))))
    -- Eliminating the pivot leaves the smaller Cauchy matrix with row and column factors.
    have hschur :
        A - B * ⅟D * C = Matrix.diagonal row * A * Matrix.diagonal col := by
      ext j k
      rw [Matrix.invOf_eq_nonsing_inv, show D⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 => xl + yl) by simp [D], Matrix.mul_diagonal,
        Matrix.diagonal_mul]
      simp [A, B, C, Matrix.mul_apply, row, col]
      field_simp [xl, yl, hxy]
      ring
    have hdet :
        (Matrix.of fun j k => (x j + y k)⁻¹).det =
          (xl + yl)⁻¹ * ((∏ j, row j) * A.det * ∏ k, col k) := by
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock,
        Matrix.det_fromBlocks₂₂, hpivot, hschur]
      simp only [Matrix.det_mul, Matrix.det_diagonal]
    -- Collect the new differences and denominators with the induction hypothesis.
    have hsmall := ih (fun j => x j.castSucc) (fun k => y k.castSucc)
      (fun j k => hxy j.castSucc k.castSucc)
    change A.det = _ at hsmall
    rw [hdet, hsmall, prod_differences_castSucc, prod_differences_castSucc,
      prod_rows_castSucc (fun j k => x j + y k)]
    simp only [row, col, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      mul_inv_rev]
    ring

/-- Square Cauchy determinant in Astra (14), in the sign convention of the boundary kernels. -/
theorem cauchy_determinant (n : ℕ) (b b' : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (Matrix.of fun j k => ((ε : ℂ) + Complex.I * ↑(b' k - b j))⁻¹).det =
      ↑(vandermonde b * vandermonde b') /
        ∏ j, ∏ k, ((ε : ℂ) + Complex.I * ↑(b' k - b j)) := by
  let x : Fin n → ℂ := fun j => -Complex.I * ↑(b j)
  let y : Fin n → ℂ := fun k => ↑ε + Complex.I * ↑(b' k)
  -- Positive real part keeps every denominator away from zero.
  have hsum (j k : Fin n) : x j + y k = ↑ε + Complex.I * ↑(b' k - b j) := by
    simp only [x, y, Complex.ofReal_sub]
    ring
  have hxy (j k : Fin n) : x j + y k ≠ 0 := by
    rw [hsum]
    intro h
    exact hε.ne' (by simpa using congrArg Complex.re h)
  have hdet := det_cauchy_add x y hxy
  -- For each pair, the two phases multiply to one.
  have hdiff (j k : Fin n) :
      (x k - x j) * (y k - y j) = ↑(b k - b j) * ↑(b' k - b' j) := by
    have hx : x k - x j = -Complex.I * ↑(b k - b j) := by
      simp only [x, Complex.ofReal_sub, mul_sub]
    have hy : y k - y j = Complex.I * ↑(b' k - b' j) := by
      simp only [y, Complex.ofReal_sub]
      ring
    rw [hx, hy, mul_mul_mul_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simpa only [hsum, vandermonde, Complex.ofReal_mul, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib, hdiff] using hdet

/-- Pair the upper and lower triangular factors of a square product with unit diagonal. -/
private theorem prod_offDiagonal_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) (hf : ∀ j, f j j = 1) :
    (∏ j, ∏ k, f j k) =
      ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (f j k * f k j) := by
  have hrow (j : Fin n) :
      (∏ k, f j k) =
        (∏ k ∈ Finset.univ.filter (j < ·), f j k) *
          ∏ k ∈ Finset.univ.filter (· < j), f j k := by
    have hset : Finset.univ.erase j =
        Finset.univ.filter (j < ·) ∪ Finset.univ.filter (· < j) := by
      ext k
      simpa only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_comm] using
          (ne_iff_lt_or_gt : j ≠ k ↔ j < k ∨ k < j)
    have hdis : Disjoint (Finset.univ.filter (j < ·)) (Finset.univ.filter (· < j)) :=
      Finset.disjoint_left.mpr fun _ hk hk' =>
        lt_asymm (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk').2
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hf, mul_one, hset,
      Finset.prod_union hdis]
  have hswap :
      (∏ j, ∏ k ∈ Finset.univ.filter (· < j), f j k) =
        ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), f k j := by
    simp only [Finset.prod_filter]
    rw [Finset.prod_comm]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, hswap]
  simp only [Finset.prod_mul_distrib]

private def shiftedGamma (d : ℝ) : ℂ :=
  Complex.Gamma (1 + Complex.I * ↑d)

private theorem shiftedGamma_ne_zero (d : ℝ) : shiftedGamma d ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp)

private theorem shiftedGamma_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) shiftedGamma := by
  -- The shifted line lies in the open half-plane on which Gamma is holomorphic.
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhol : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun m hm => by
      have h := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at h
      exact (not_lt_of_ge (h ▸ neg_nonpos.mpr (Nat.cast_nonneg m))) hz)).differentiableWithinAt
  have hline : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun d : ℝ => (1 : ℂ) + Complex.I * ↑d) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine contDiff_iff_contDiffAt.mpr fun d => ?_
  have han := hhol.analyticOnNhd hopen (1 + Complex.I * ↑d) (by simp)
  exact han.restrictScalars.contDiffAt.comp d hline.contDiffAt

private theorem shiftedGamma_pair (d : ℝ) :
    shiftedGamma d * shiftedGamma (-d) = ↑(Complex.normSq (shiftedGamma d)) := by
  have hconj : shiftedGamma (-d) = starRingEnd ℂ (shiftedGamma d) := by
    unfold shiftedGamma
    rw [← Complex.Gamma_conj]
    simp
  rw [hconj, Complex.normSq_eq_conj_mul_self, mul_comm]

private theorem shiftedGamma_density (d : ℝ) :
    d ^ 2 * (Complex.normSq (shiftedGamma d))⁻¹ = d * Real.sinh (Real.pi * d) / Real.pi := by
  -- Extend the nonzero-gap identity by continuity.
  have hleft : Continuous (fun t : ℝ => t ^ 2 * (Complex.normSq (shiftedGamma t))⁻¹) :=
    (continuous_id.pow 2).mul ((Complex.continuous_normSq.comp
      shiftedGamma_smooth.continuous).inv₀ fun t => (Complex.normSq_pos.mpr
        (shiftedGamma_ne_zero t)).ne')
  have hright : Continuous (fun t : ℝ => t * Real.sinh (Real.pi * t) / Real.pi) := by
    fun_prop
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hleft hright ?_) d
  intro d hd
  change d ≠ 0 at hd
  let z : ℂ := Complex.I * ↑d
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd)
  -- Recurrence and reflection evaluate the shifted pair away from a zero gap.
  have hp : (Real.pi : ℂ) * z = ↑(Real.pi * d) * Complex.I := by
    push_cast [z]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * z) = ↑(Real.sinh (Real.pi * d)) * Complex.I := by
    rw [hp, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh : Real.sinh (Real.pi * d) ≠ 0 := fun h =>
    mul_ne_zero Real.pi_ne_zero hd (Real.sinh_eq_zero.mp h)
  have hrec : shiftedGamma d = z * Complex.Gamma z := by
    simpa only [shiftedGamma, z, add_comm] using Complex.Gamma_add_one z hz
  have hneg : shiftedGamma (-d) = Complex.Gamma (1 - z) := by
    simp [shiftedGamma, z, sub_eq_add_neg]
  have hval : (↑(Complex.normSq (shiftedGamma d)) : ℂ) =
      ↑(Real.pi * d / Real.sinh (Real.pi * d)) := by
    rw [← shiftedGamma_pair, hrec, hneg, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs]
    push_cast [z]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsinh]
  have hreal := Complex.ofReal_injective hval
  change d ^ 2 * (Complex.normSq (shiftedGamma d))⁻¹ =
    d * Real.sinh (Real.pi * d) / Real.pi
  rw [hreal]
  field_simp [hd, Real.pi_ne_zero, hsinh]

/-- Smooth positive spectral factor and the diagonal amplitude normalization, Astra (15)–(16). -/
theorem sklyanin_smooth_factor (n : ℕ) :
    ∃ r : (Fin n → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r ∧ r 0 = 1 ∧
      (∀ b, 0 < r b ∧ rho b = vandermonde b ^ 2 * r b) ∧
      ∀ b, (↑(vandermonde b ^ 2 * r b ^ 2) : ℂ) *
        (∏ j, ∏ k, Complex.Gamma (1 + Complex.I * ↑(b k - b j))) = ↑(rho b) := by
  let g : ℝ → ℝ := fun d => Complex.normSq (shiftedGamma d)
  let r : (Fin n → ℝ) → ℝ := fun b =>
    ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (g (b k - b j))⁻¹
  have hg (d : ℝ) : 0 < g d := Complex.normSq_pos.mpr (shiftedGamma_ne_zero d)
  -- Form the smooth inverse of the paired shifted factor before taking the product.
  have hnorm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.normSq := by
    change ContDiff ℝ _ (fun z : ℂ => z.re * z.re + z.im * z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun d => (g d)⁻¹) :=
    (hnorm.comp shiftedGamma_smooth).inv (fun d => (hg d).ne')
  have hrdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r := by
    refine contDiff_prod fun j _ => contDiff_prod fun k _ => hs.comp ?_
    fun_prop
  have hr0 : r 0 = 1 := by simp [r, g, shiftedGamma]
  have hrpos (b : Fin n → ℝ) : 0 < r b :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => inv_pos.mpr (hg _)
  -- Each density factor is the corresponding squared gap times the smooth factor.
  have hrho (b : Fin n → ℝ) : rho b = vandermonde b ^ 2 * r b := by
    simp only [rho, vandermonde, r, g, pow_two, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => by
      simpa only [pow_two] using (shiftedGamma_density (b k - b j)).symm
  refine ⟨r, hrdiff, hr0, fun b => ⟨hrpos b, hrho b⟩, fun b => ?_⟩
  -- The diagonal Gamma terms are one. Each off-diagonal pair cancels a factor of r.
  have hpair := prod_offDiagonal_pairs (fun j k => shiftedGamma (b k - b j))
    (fun j => by simp [shiftedGamma])
  have hcancel : (r b : ℂ) * (∏ j, ∏ k, shiftedGamma (b k - b j)) = 1 := by
    rw [hpair]
    simp only [r, Complex.ofReal_prod, Complex.ofReal_inv, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    apply Finset.prod_eq_one
    intro k _
    rw [show b j - b k = -(b k - b j) by ring, shiftedGamma_pair]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hg _).ne')
  change (↑(vandermonde b ^ 2 * r b ^ 2) : ℂ) *
    (∏ j, ∏ k, shiftedGamma (b k - b j)) = _
  simp only [hrho, Complex.ofReal_mul, pow_two, mul_assoc, hcancel, mul_one]

end
end PathLaws.Whittaker
