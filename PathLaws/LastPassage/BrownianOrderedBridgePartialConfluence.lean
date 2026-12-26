module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block

/-! Boundary Gaussian determinant limits for partially coalescing bridge pins. -/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped BigOperators ContDiff fwdDiff NNReal Topology

namespace PathLaws

local notation "∇_[" h "]" => (fun (g : ℝ → ℝ) (u : ℝ) => g u - g (u - h))

/-- The iterated backward difference at the shifted pin equals the forward
difference at the corresponding left endpoint. This is the row-shift identity
used by `det_partial_confluence_eq` for DV, Definition 2.2. -/
public theorem backwardDiff_iter_eq_fwdDiff_iter (h : ℝ) (k : ℕ) (f : ℝ → ℝ)
    (a b : ℝ) :
    (∇_[h]^[k] f) (a + h * b) = (Δ_[h]^[k] f) (a + h * (b - k)) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    -- The backward and forward differences traverse the same spaced points.
    rw [Function.iterate_succ_apply']
    change (∇_[h]^[k] f) (a + h * b) - (∇_[h]^[k] f) (a + h * b - h) = _
    have hprev : a + h * b - h = a + h * (b - 1) := by ring
    rw [hprev, ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_succ]
    have hlast : a + h * (b - ((k : ℝ) + 1)) + h = a + h * (b - k) := by ring
    have hfirst : a + h * (b - 1 - k) = a + h * (b - ((k : ℝ) + 1)) := by ring
    rw [hlast, hfirst]

/-- The number of earlier pins that coincide with the pin at row `i`, used in
the determinant calculation for the weak-pin convention of DV, Definition 2.2. -/
noncomputable def pinTieOrder {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact ((Finset.Iio i).filter (fun l => x l = x i)).card

private theorem pinTieOrder_block {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) (i : Fin n) :
    pinTieOrder x i ≤ i.val ∧
      ∀ l : Fin n, i.val - pinTieOrder x i ≤ l.val → l ≤ i → x l = x i := by
  classical
  -- The first pin in the tied prefix determines the whole block.
  let B := (Finset.Iic i).filter (fun l => x l = x i)
  have hi : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, rfl⟩
  let b := B.min' ⟨i, hi⟩
  have hb : b ∈ B := Finset.min'_mem B ⟨i, hi⟩
  obtain ⟨hbi, hbx⟩ := Finset.mem_filter.mp hb
  have hsame (l : Fin n) (hbl : b ≤ l) (hli : l ≤ i) : x l = x i :=
    le_antisymm (hx hli) (hbx ▸ hx hbl)
  -- Counting the earlier indices in the block gives its distance from row i.
  have hblock : (Finset.Iio i).filter (fun l => x l = x i) = Finset.Ico b i := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Ico]
    constructor
    · rintro ⟨hli, hlx⟩
      exact ⟨Finset.min'_le B l (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hli.le, hlx⟩),
        hli⟩
    · rintro ⟨hbl, hli⟩
      exact ⟨hli, hsame l hbl hli.le⟩
  have hk : pinTieOrder x i = i.val - b.val := by
    rw [pinTieOrder, hblock, Fin.card_Ico]
  have hbval : b.val ≤ i.val := (Finset.mem_Iic.mp hbi : b ≤ i)
  refine ⟨by rw [hk]; omega, fun l hl hli => hsame l ?_ hli⟩
  rw [hk] at hl
  show b.val ≤ l.val
  omega

/-- An auxiliary determinant identity for the weak-pin convention in DV,
Definition 2.2. Replacing each row by its backward difference of the within-block
order and dividing it by the corresponding power of the spacing divides the
original determinant by the product of these powers. -/
theorem det_partial_confluence_eq {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (f : ℝ → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.of fun (i j : Fin n) => f (x i + ε * (i : ℝ)) j).det /
        ε ^ (∑ i : Fin n, pinTieOrder x i) =
      (Matrix.of fun (i j : Fin n) =>
        (∇_[ε]^[pinTieOrder x i] (fun u => f u j))
          (x i + ε * (i : ℝ)) / ε ^ pinTieOrder x i).det := by
  classical
  let k := pinTieOrder x
  let first (i : Fin n) : ℕ := i.val - k i
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f (x i + ε * (i : ℝ)) j
  -- Multiplication on the left replaces each row by the binomial combination
  -- with that row's tied predecessors.
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l =>
    if first i ≤ l.val ∧ l ≤ i then
      (-1 : ℝ) ^ (k i - (l.val - first i)) * ((k i).choose (l.val - first i) : ℝ)
    else 0
  have htri : C.IsLowerTriangular := by
    intro i l hil
    change i < l at hil
    simp [C, not_le_of_gt hil]
  have hdiag (i : Fin n) : C i i = 1 := by
    have hk : k i ≤ i.val := (pinTieOrder_block x hx i).1
    have hoffset : i.val - first i = k i := by dsimp [first]; omega
    have hfirst : first i ≤ i.val := Nat.sub_le _ _
    simp [C, hfirst, hoffset]
  have hdet : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C htri]
    simp only [hdiag, Finset.prod_const_one]
  -- Reindex each row sum by its offset from the first tied pin.
  have hentry (i j : Fin n) :
      (C * A) i j = (Δ_[ε]^[k i] (fun u => f u j))
        (x i + ε * ((i : ℝ) - k i)) := by
    let S := Finset.univ.filter (fun l : Fin n => first i ≤ l.val ∧ l ≤ i)
    have hmem (l : Fin n) : l ∈ S ↔ first i ≤ l.val ∧ l ≤ i := by simp [S]
    have hk : k i ≤ i.val := (pinTieOrder_block x hx i).1
    have hfirst : first i + k i = i.val := Nat.sub_add_cancel hk
    rw [Matrix.mul_apply, fwdDiff_iter_eq_sum_shift]
    simp only [C, A, Matrix.of_apply, ite_mul, zero_mul, ← Finset.sum_filter]
    change (∑ l ∈ S, _) = _
    refine Finset.sum_bij (fun l _ => l.val - first i) ?_ ?_ ?_ ?_
    · intro l hl
      have hli : l.val ≤ i.val := ((hmem l).mp hl).2
      exact Finset.mem_range.mpr (by omega)
    · intro l hl m hm heq
      have hl' := ((hmem l).mp hl).1
      have hm' := ((hmem m).mp hm).1
      exact Fin.ext (by omega)
    · intro m hm
      have hmk := Finset.mem_range.mp hm
      let l : Fin n := ⟨first i + m, by have := i.isLt; omega⟩
      refine ⟨l, (hmem l).mpr ⟨?_, ?_⟩, ?_⟩
      · show first i ≤ first i + m
        omega
      · show first i + m ≤ i.val
        omega
      · show first i + m - first i = m
        omega
    · intro l hl
      obtain ⟨hfl, hli⟩ := (hmem l).mp hl
      have hxl : x l = x i := (pinTieOrder_block x hx i).2 l hfl hli
      have hstart : (first i : ℝ) = (i : ℝ) - k i := Nat.cast_sub hk
      have hoffset : ((l.val - first i : ℕ) : ℝ) = (l : ℝ) - (first i : ℝ) :=
        Nat.cast_sub hfl
      have hpoint : x i + ε * ((i : ℝ) - k i) + (l.val - first i) • ε =
          x l + ε * (l : ℝ) := by
        rw [hxl, nsmul_eq_mul, hoffset, hstart]
        ring
      simp only [hpoint, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
  -- The unscaled row operation has determinant one. Pull out the row divisors.
  have hunscaled : (C * A).det = A.det := by
    rw [Matrix.det_mul, hdet, one_mul]
  have hscaled : (Matrix.of fun (i j : Fin n) =>
      (∇_[ε]^[k i] (fun u => f u j)) (x i + ε * (i : ℝ)) / ε ^ k i) =
      Matrix.of (fun i j => (ε ^ k i)⁻¹ * (C * A) i j) := by
    ext i j
    simp only [Matrix.of_apply, backwardDiff_iter_eq_fwdDiff_iter, hentry, div_eq_inv_mul]
  change A.det / ε ^ (∑ i, k i) = _
  rw [hscaled, Matrix.det_mul_column, hunscaled,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  exact (div_eq_iff (pow_ne_zero _ hε.ne')).2 (by field_simp)

private theorem hasDerivAt_fwdDiff_iter (h : ℝ) (k : ℕ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (a : ℝ) :
    HasDerivAt (Δ_[h]^[k] f) ((Δ_[h]^[k] (deriv f)) a) a := by
  induction k generalizing a with
  | zero =>
    simpa only [Function.iterate_zero_apply] using (hf a).hasDerivAt
  | succ k ih =>
    -- Differentiate the two translated terms of the next difference.
    simp only [Function.iterate_succ_apply', fwdDiff]
    exact (HasDerivAt.comp_add_const a h (ih (a + h))).sub (ih a)

/-- For a positive spacing, the normalized iterated forward difference equals
an iterated derivative at an intermediate point. This is the mean-value step
used in `tendsto_gaussian_det_partial_confluence` for the boundary Gaussian
determinant. -/
public theorem exists_iteratedDeriv_eq_fwdDiff_div (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c ∈ Icc a (a + k * h), iteratedDeriv k f c = (Δ_[h]^[k] f) a / h ^ k := by
  induction k generalizing a f with
  | zero =>
    exact ⟨a, by simp, by simp⟩
  | succ k ih =>
    -- The slope of the k-th difference is its derivative at an interior point.
    have hderiv (u : ℝ) :=
      hasDerivAt_fwdDiff_iter h k (hf.differentiable (by simp)) u
    have hd : Differentiable ℝ (Δ_[h]^[k] f) := fun u => (hderiv u).differentiableAt
    obtain ⟨b, hb, hslope⟩ := exists_deriv_eq_slope (Δ_[h]^[k] f)
      (lt_add_of_pos_right a hh) hd.continuous.continuousOn hd.differentiableOn
    rw [(hderiv b).deriv, add_sub_cancel_left] at hslope
    -- Apply the induction hypothesis to the derivative on the shifted interval.
    obtain ⟨c, hc, heq⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 b
    refine ⟨c, ⟨hb.1.le.trans hc.1, ?_⟩, ?_⟩
    · push_cast
      linarith only [hb.2, hc.2]
    · rw [iteratedDeriv_succ', heq, hslope, div_div, pow_succ, mul_comm (h ^ k) h,
        Function.iterate_succ_apply', fwdDiff]

private theorem tendsto_fwdDiff_iter_div (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) :
    Tendsto (fun ε : ℝ => (Δ_[ε]^[k] f) (a + ε * b) / ε ^ k)
      (𝓝[>] 0) (𝓝 (iteratedDeriv k f a)) := by
  classical
  -- Select the mean-value points on the right of zero.
  have hex (ε : ℝ) : ∃ c, 0 < ε →
      c ∈ Icc (a + ε * b) (a + ε * b + k * ε) ∧
        iteratedDeriv k f c = (Δ_[ε]^[k] f) (a + ε * b) / ε ^ k := by
    by_cases hε : 0 < ε
    · obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_eq_fwdDiff_div k hf (a + ε * b) hε
      exact ⟨c, fun _ => ⟨hc, heq⟩⟩
    · exact ⟨a, fun h => (hε h).elim⟩
  choose c hc using hex
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  -- Both endpoints converge to a, so the mean-value points do as well.
  have hleft : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun ε : ℝ => a + ε * b) := by fun_prop
    exact (h.tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun ε : ℝ => a + ε * b + k * ε) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun ε : ℝ => a + ε * b + k * ε) := by fun_prop
    exact (h.tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds
  have hc_lim : Tendsto c (𝓝[>] 0) (𝓝 a) :=
    hleft.squeeze' hright (hpos.mono fun ε hε => (hc ε hε).1.1)
      (hpos.mono fun ε hε => (hc ε hε).1.2)
  -- Continuity of the k-th derivative identifies the quotient's limit.
  have hcont := hf.continuous_iteratedDeriv k (by simp)
  exact (hcont.continuousAt.tendsto.comp hc_lim).congr'
    (hpos.mono fun ε hε => (hc ε hε).2)

/-- The Gaussian boundary determinant along positive rank spacing converges
after division by the total power from tied pins. The limiting rows are
derivatives in the starting coordinate of orders given by the within-block ranks.
This is an analytic auxiliary for the weak-pin convention in DV, Definition 2.2
and the paragraph following Lemma 2.5. -/
theorem tendsto_gaussian_det_partial_confluence {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (z : Fin n → ℝ) (s : ℝ≥0) (hs : 0 < s) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i + ε * (i : ℝ)) s (z j)).det /
        ε ^ (∑ i : Fin n, pinTieOrder x i))
      (𝓝[>] 0) (𝓝 (Matrix.of fun (i j : Fin n) =>
        iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)).det) := by
  -- Smoothness in the starting coordinate gives the entrywise difference limit.
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε => Matrix.of fun i j =>
    (∇_[ε]^[pinTieOrder x i] (fun u => gaussianPDFReal u s (z j)))
      (x i + ε * (i : ℝ)) / ε ^ pinTieOrder x i
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 D) := by
    change Tendsto (fun ε i j => A ε i j) (𝓝[>] 0) (𝓝 (fun i j => D i j))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hsmooth : ContDiff ℝ ∞ (fun u => gaussianPDFReal u s (z j)) := by
      simp only [gaussianPDFReal_def]
      have hquad : ContDiff ℝ ∞ (fun u : ℝ => -(z j - u) ^ 2) := by fun_prop
      have hden : (2 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hs.ne')
      exact contDiff_const.mul ((hquad.div contDiff_const fun _ => hden).exp)
    simp only [A, D, Matrix.of_apply, backwardDiff_iter_eq_fwdDiff_iter]
    exact tendsto_fwdDiff_iter_div (pinTieOrder x i) hsmooth (x i) _
  -- Take determinants and transfer the convergence through the exact identity.
  have hD : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) :=
    continuous_id.matrix_det
  refine (hD.continuousAt.tendsto.comp hA).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (det_partial_confluence_eq x hx (fun u j => gaussianPDFReal u s (z j)) hε).symm

end PathLaws
