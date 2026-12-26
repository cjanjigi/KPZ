module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.StripRecurrence
import all PathLaws.Macdonald.BranchingParts.StripNormalization
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.BranchingParts.RowSums
import all PathLaws.Macdonald.BranchingParts.Pieri

/-! Coefficient comparison for the first difference equation of Borodin–Corwin `prop5`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

private def firstSum (q : QParameter) (t : TParameter) (nu : Fin n → ℕ) : ℂ :=
  ∑ i, spectral (q.1 : ℂ) (t.1 : ℂ) nu i

private lemma firstSum_eq (q : QParameter) (t : TParameter) (lam : QPartition n) :
    firstSum q t lam.val = macdonaldDifferenceEigenvalue n q t 1 lam := by
  simp [firstSum, spectral, macdonaldDifferenceEigenvalue, powersetCard_one]

-- On a marked coordinate the lower eigenvalue has a factor 1/q.
-- Combining the two operator terms replaces it by t/q.
private lemma selected_sum (q : QParameter) (t : TParameter) (nu : Fin n → ℕ)
    (S : Finset (Fin n)) (hp : ∀ i ∈ S, 0 < nu i) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    (Q - 1) * (∑ j, selectedY (T / Q) (spectral Q T nu) S j) =
      (Q - T) * firstSum q t (decrementParts nu S) + (T - 1) * firstSum q t nu := by
  intro Q T
  have hq : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  unfold firstSum
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (Q - 1) * selectedY (T / Q) (spectral Q T nu) S i =
    (Q - T) * spectral Q T (decrementParts nu S) i + (T - 1) * spectral Q T nu i
  rw [spectral_decrement hq nu S hp, selectedY]
  split
  · field_simp
    ring
  · ring

-- Passing to the next rank adds n powers of t to the spectral product.
private lemma product_lastPower (q : QParameter) (t : TParameter)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (z : ℂ) (hz : z ≠ 0) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    (∏ i, spectral Q T lam i) * lastPower z lam nu =
      (∏ j, spectral Q T nu j) * T ^ n * lastPower (Q * z) lam nu := by
  intro Q T
  have hq : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have he : (∑ i : Fin (n + 1), (n + 1 - 1 - i.val)) =
      n + ∑ j : Fin n, (n - 1 - j.val) := by
    rw [Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    omega
  simp only [lastPower, spectral, prod_mul_distrib, prod_pow_eq_pow_sum, he, pow_add, mul_pow]
  field_simp

-- Separate the two lower eigenvalues inside the determinant expansion.
private lemma selected_series (q : QParameter) (t : TParameter) (lam : Fin (n + 1) → ℕ)
    (nu : Fin n → ℕ) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let A := rowSeries q t lam (-1) (fun _ => 1) nu
    let B := rowSeries q t lam (-1) (firstSum q t) nu
    (Q - 1) * (∑ S ∈ univ.powerset, (-1 : ℂ) ^ S.card *
      ((firstSum q t lam - ∑ j, selectedY (T / Q) (spectral Q T nu) S j) *
        rowCoefficient q t nu lam S)) =
      (Q - 1) * firstSum q t lam * A - (Q - T) * B - (T - 1) * firstSum q t nu * A := by
  intro Q T A B
  unfold A B rowSeries
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hp : ∀ i ∈ S, 0 < nu i
  · have h := selected_sum q t nu S hp
    dsimp only at h
    unfold Q T
    linear_combination -((-1 : ℂ) ^ S.card * rowCoefficient q t nu lam S) * h
  · have h : rowCoefficient q t nu lam S = 0 :=
      dite_eq_right fun he => hp he.2
    simp [h]

-- Match the last-coordinate shift with the two old-coordinate terms.
private lemma first_coefficients (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (hl : Antitone lam) (nu : Fin n → ℕ) (hn : Antitone nu)
    (z : ℂ) (hz : z ≠ 0) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let A := rowSeries q t lam (-1) (fun _ => 1) nu
    let B := rowSeries q t lam (-1) (firstSum q t) nu
    let C := rowSeries q t lam (-(T / Q)⁻¹) (fun _ => 1) nu
    let W := lastPower z lam nu
    (Q - T) * (W * B) + (T - 1) * (W * (A * firstSum q t nu)) +
      (Q - 1) * T ^ n * (lastPower (Q * z) lam nu * C) =
      (Q - 1) * firstSum q t lam * (W * A) := by
  intro Q T A B C W
  by_cases hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1
  case neg =>
    have hr := (stripCoefficients_zero_of_not_between q t nu lam hb).1
    simp [A, B, C, rowSeries, hr]
  let X := ∏ i, spectral Q T lam i
  let Y := ∏ j, spectral Q T nu j
  have hy : Y ≠ 0 := by
    have hq : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
    have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
    exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hT)
  have he : Y * ((Q - 1) * firstSum q t lam * A - (Q - T) * B - (T - 1) * firstSum q t nu * A) =
      (Q - 1) * (X * C) := by
    rw [← selected_series q t lam nu, mul_left_comm Y, firstSum,
      strip_first_difference_recurrence q t ht nu lam hn hl hb]
    simp only [C, rowSeries, mul_one, X, Q, T]
  have hw : X * W = Y * T ^ n * lastPower (Q * z) lam nu :=
    product_lastPower q t lam nu z hz
  apply mul_left_cancel₀ hy
  linear_combination -W * he - (Q - 1) * C * hw

end

end PathLaws.Macdonald
