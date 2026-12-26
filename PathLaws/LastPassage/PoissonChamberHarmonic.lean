module

public import PathLaws.LastPassage.BrownianChamberDoob
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Vandermonde on the Poisson chamber -/

@[expose] public section

namespace PathLaws

/-- A unit jump in coordinate `i`, as in O'Connell–Yor (2002), section 3. -/
def poissonChamberJump {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  fun j => x j + if j = i then 1 else 0

/-- The initial Vandermonde is positive in the strict chamber, by
`vandermonde_det_pos_of_strictMono`. -/
theorem poisson_vandermonde_pos {n : ℕ} (x : Fin n → ℤ) (hx : StrictMono x) :
    0 < (Matrix.vandermonde (fun i => (x i : ℝ))).det := by
  -- Integer order is preserved by the real cast.
  apply vandermonde_det_pos_of_strictMono
  intro i j hij
  change (x i : ℝ) < (x j : ℝ)
  exact_mod_cast hx hij

/-- A unit jump out of the strict chamber lands on its boundary, as in
O'Connell–Yor (2002), section 3. -/
theorem poisson_vandermonde_jump_eq_zero {n : ℕ} (x : Fin n → ℤ)
    (hx : StrictMono x) (i : Fin n) (hjump : ¬ StrictMono (poissonChamberJump x i)) :
    (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det = 0 := by
  classical
  -- A unit jump preserves weak ordering of integer coordinates.
  have hmono : Monotone (poissonChamberJump x i) := by
    intro a b hab
    by_cases heq : a = b
    · subst b; exact le_rfl
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hgap := hx hlt
      simp only [poissonChamberJump]
      split <;> split <;> omega
  -- Failure of strict ordering forces two coordinates to coincide.
  have hni : ¬ Function.Injective (poissonChamberJump x i) := by
    intro hinj
    exact hjump (hmono.strictMono_of_injective hinj)
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  -- Equal rows make the Vandermonde determinant vanish.
  apply Matrix.det_zero_of_row_eq hne
  funext j
  simp only [Matrix.vandermonde_apply, hab]

/-- Unit-jump Vandermonde values are nonnegative from the strict chamber,
by `poisson_vandermonde_pos` and `poisson_vandermonde_jump_eq_zero`. -/
theorem poisson_vandermonde_jump_nonneg {n : ℕ} (x : Fin n → ℤ)
    (hx : StrictMono x) (i : Fin n) :
    0 ≤ (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det := by
  -- The jump is either in the chamber or on its boundary.
  by_cases h : StrictMono (poissonChamberJump x i)
  · exact (poisson_vandermonde_pos _ h).le
  · rw [poisson_vandermonde_jump_eq_zero x hx i h]

/-- The unrestricted unit-jump sum is harmonic, including dimension zero,
as in O'Connell–Yor (2002), section 3. -/
theorem poisson_vandermonde_jump_sum {n : ℕ} (x : Fin n → ℤ) :
    (∑ i : Fin n, (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det) =
      (n : ℝ) * (Matrix.vandermonde (fun j => (x j : ℝ))).det := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde (fun i => (x i : ℝ))
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde (fun i => (x i : ℝ) + 1)
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun k j => (Nat.choose j.val k.val : ℝ))
  -- The binomial theorem expresses the simultaneous shift as a triangular change of basis.
  have hshift : B = A * T := by
    ext i j
    simp only [B, A, T, Matrix.vandermonde_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [add_pow]
    simp only [one_pow, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (x i : ℝ) ^ k * (Nat.choose j.val k : ℝ))]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt))
    intro k hk hnot
    have hjk : j.val < k := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hjk]
  -- Replacing one row gives the corresponding diagonal entry of B times the adjugate.
  have hrow (i : Fin n) :
      (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det =
        (B * A.adjugate) i i := by
    have heq : Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ)) =
        A.updateRow i (B i) := by
      ext j k
      by_cases h : j = i
      · subst j
        simp [A, B, poissonChamberJump, Matrix.vandermonde_apply]
      · simp [A, B, poissonChamberJump, Matrix.vandermonde_apply, h]
    rw [heq, Matrix.det_eq_sum_mul_adjugate_row _ i, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.adjugate_apply,
      Matrix.updateRow_idem]
  -- Cyclicity and the adjugate identity reduce the trace to the diagonal of T.
  calc
    _ = (B * A.adjugate).trace := by simp only [Matrix.trace, Matrix.diag_apply, hrow]
    _ = (T * (A.adjugate * A)).trace := by
      rw [hshift, Matrix.trace_mul_cycle, Matrix.trace_mul_comm (A.adjugate * A) T]
    _ = A.det * (n : ℝ) := by
      rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      simp [Matrix.trace, Matrix.diag_apply, T, Nat.choose_self]
    _ = _ := by simp only [A, mul_comm]

/-- Normalized unit-jump weights are nonnegative and sum to one for a
positive-dimensional strict chamber, as in O'Connell–Yor (2002), section 3. -/
theorem poisson_vandermonde_jump_weights {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ)
    (hx : StrictMono x) :
    (∀ i : Fin n, 0 ≤ (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det /
      ((n : ℝ) * (Matrix.vandermonde (fun j => (x j : ℝ))).det)) ∧
    (∑ i : Fin n, (Matrix.vandermonde (fun j => (poissonChamberJump x i j : ℝ))).det /
      ((n : ℝ) * (Matrix.vandermonde (fun j => (x j : ℝ))).det)) = 1 := by
  -- Positivity of the denominator lets us normalize the nonnegative values.
  have hden : 0 < (n : ℝ) * (Matrix.vandermonde (fun j => (x j : ℝ))).det :=
    mul_pos (Nat.cast_pos.mpr hn) (poisson_vandermonde_pos x hx)
  constructor
  · intro i
    exact div_nonneg (poisson_vandermonde_jump_nonneg x hx i) hden.le
  · -- The harmonic identity gives total mass one.
    rw [← Finset.sum_div, poisson_vandermonde_jump_sum, div_self (ne_of_gt hden)]

end PathLaws
