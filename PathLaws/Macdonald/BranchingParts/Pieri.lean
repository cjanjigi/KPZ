module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.StripRecurrence
import all PathLaws.Macdonald.BranchingParts.StripNormalization
import all PathLaws.Macdonald.BranchingParts.ColumnPoles
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.BranchingParts.RowSums

/-! Vertical Pieri by rank induction, an alternative derivation of Borodin–Corwin
`piereEqn`. The free multiplier on each lower row also serves the first shift. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

private def lowerSum (q : QParameter) (t : TParameter) (lam : Fin (n + 2) → ℕ)
    (z : ℂ) (c : (Fin (n + 1) → ℕ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  ∑ mu ∈ Iic (fun i : Fin (n + 1) => lam i.castSucc),
    horizontal q t mu lam * lastPower z lam mu * c mu * tableauValue q t mu x

private def boxSum (q : QParameter) (t : TParameter) (lam : Fin (n + 2) → ℕ)
    (z : ℂ) (c : (Fin (n + 1) → ℕ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  ∑ nu ∈ Iic (topBox lam), lastPower z lam nu * c nu * tableauValue q t nu x

private def rowSeries (q : QParameter) (t : TParameter) (lam : Fin (n + 1) → ℕ)
    (w : ℂ) (c : (Fin n → ℕ) → ℂ) (nu : Fin n → ℕ) : ℂ :=
  ∑ S ∈ univ.powerset, w ^ S.card * rowCoefficient q t nu lam S * c (decrementParts nu S)

private lemma tableau_lower (q : QParameter) (t : TParameter) (lam : Fin (n + 2) → ℕ)
    (x : Fin (n + 1) → ℂ) (z : ℂ) (hz : z ≠ 0) :
    tableauValue q t lam (Fin.snoc x z) = lowerSum q t lam z (fun _ => 1) x := by
  simpa only [lowerSum, mul_one] using
    tableauValue_snoc q t lam x z hz (fun i => lam i.castSucc) (fun _ => le_rfl)

-- Expand the elementary product in the lower rank. The increase in row size
-- transfers one factor of z per mark to the generating parameter.
private lemma expand_rows (q : QParameter) (t : TParameter) (ht : 0 < t.1) (lam : Fin (n + 2) → ℕ)
    (x : Fin (n + 1) → ℂ) (z u : ℂ) (hz : z ≠ 0) (c : (Fin (n + 1) → ℕ) → ℂ)
    (hp : ∀ mu : Fin (n + 1) → ℕ, Antitone mu →
      elementary u x * tableauValue q t mu x =
        ∑ S ∈ univ.powerset, u ^ S.card * vertical q t mu S *
          tableauValue q t (incrementParts mu S) x) :
    elementary u x * lowerSum q t lam z c x =
      boxSum q t lam z (rowSeries q t lam (u * z) c) x := by
  let b := fun i : Fin (n + 1) => lam i.castSucc
  let f := fun (S : Finset (Fin (n + 1))) mu nu =>
    lastPower z lam nu * (u * z) ^ S.card * c mu * tableauValue q t nu x
  have e (mu : Fin (n + 1) → ℕ) :
      elementary u x * (horizontal q t mu lam * lastPower z lam mu * c mu * tableauValue q t mu x) =
        ∑ S ∈ univ.powerset, horizontal q t mu lam * vertical q t mu S *
          f S mu (incrementParts mu S) := by
    by_cases h : Interlaces mu lam
    · rw [mul_left_comm, hp mu (lower_antitone h), mul_sum]
      apply sum_congr rfl
      intro S _
      have hw : lastPower z lam (incrementParts mu S) * (u * z) ^ S.card =
          lastPower z lam mu * u ^ S.card := by
        unfold lastPower
        rw [sum_increment, pow_add, mul_pow]
        field_simp
      unfold f
      rw [hw]
      ac_rfl
    · simp [horizontal, h]
  unfold lowerSum boxSum rowSeries
  rw [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  have hf (S mu nu) (hn : ¬ Antitone nu) : f S mu nu = 0 := by
    simp [f, tableauValue, hn]
  simp_rw [fun S => row_translate q t ht lam S (f S) (hf S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro nu _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro S _
  unfold f
  ac_rfl

-- For an upper mark set the increased size gives the same generating parameter.
private lemma expand_columns (q : QParameter) (t : TParameter) (ht : 0 < t.1) (lam : Fin (n + 2) → ℕ)
    (x : Fin (n + 1) → ℂ) (z u : ℂ) (hz : z ≠ 0) :
    (∑ S ∈ univ.powerset, u ^ S.card * vertical q t lam S *
      tableauValue q t (incrementParts lam S) (Fin.snoc x z)) =
    boxSum q t lam z (fun nu =>
      ∑ S ∈ univ.powerset, (u * z) ^ S.card * columnCoefficient q t nu lam S) x := by
  have hb (S : Finset (Fin (n + 2))) (i : Fin (n + 1)) :
      incrementParts lam S i.castSucc ≤ topBox lam i := by
    unfold incrementParts topBox
    split <;> omega
  simp_rw [fun S => tableauValue_snoc q t (incrementParts lam S) x z hz _ (hb S), mul_sum]
  rw [sum_comm]
  unfold boxSum
  apply sum_congr rfl
  intro nu _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro S _
  have he : columnCoefficient q t nu lam S = horizontal q t nu (incrementParts lam S) *
      vertical q t lam S := by
    unfold columnCoefficient horizontal
    split
    · next h =>
      rw [vertical_eq q t ht lam S (interlaced_upper_antitone _ _ h)]
      rfl
    · rw [zero_mul]
  rw [he, lastPower, lastPower, sum_increment, pow_add, mul_pow]
  simp only [div_eq_mul_inv]
  ring

-- Apply the determinant recurrence at each output shape separately.
private lemma pieri_step (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 2) → ℕ) (hl : Antitone lam) (x : Fin (n + 1) → ℂ) (z u : ℂ) (hz : z ≠ 0)
    (hp : ∀ mu : Fin (n + 1) → ℕ, Antitone mu →
      elementary u x * tableauValue q t mu x =
        ∑ S ∈ univ.powerset, u ^ S.card * vertical q t mu S *
          tableauValue q t (incrementParts mu S) x) :
    elementary u (Fin.snoc x z) * tableauValue q t lam (Fin.snoc x z) =
      ∑ S ∈ univ.powerset, u ^ S.card * vertical q t lam S *
        tableauValue q t (incrementParts lam S) (Fin.snoc x z) := by
  have hE : elementary u (Fin.snoc x z) = (1 + u * z) * elementary u x := by
    unfold elementary
    rw [Fin.prod_univ_castSucc, mul_comm]
    simp
  rw [hE, tableau_lower q t lam x z hz, mul_assoc, expand_rows q t ht lam x z u hz _ hp,
    expand_columns q t ht lam x z u hz, boxSum, boxSum, mul_sum]
  apply sum_congr rfl
  intro nu _
  by_cases hn : Antitone nu
  · by_cases hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1
    · simp only [rowSeries, mul_one]
      rw [← mul_assoc, mul_left_comm (1 + u * z), strip_pieri_recurrence q t ht nu lam hn hl hb]
    · obtain ⟨hr, hc⟩ := stripCoefficients_zero_of_not_between q t nu lam hb
      simp [rowSeries, hr, hc]
  · simp [tableauValue, hn]

private lemma tableau_pieri (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (hl : Antitone lam) (x : Fin (n + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0) (u : ℂ) :
    elementary u x * tableauValue q t lam x =
      ∑ S ∈ univ.powerset, u ^ S.card * vertical q t lam S *
        tableauValue q t (incrementParts lam S) x := by
  induction n with
  | zero =>
    -- In one variable the only strips are the empty strip and a single box.
    have ha (mu : Fin 1 → ℕ) : Antitone mu := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
    have hv (S : Finset (Fin 1)) : vertical q t lam S = 1 := by
      simp [vertical, ha]
    have hu : (univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
    rw [hu]
    simp [elementary, tableauValue, ha, macdonaldPPoly_one_variable, hv,
      incrementParts]
    ring
  | succ n ih =>
    -- Split off the last coordinate before applying the lower-rank expansion.
    let y := fun i : Fin (n + 1) => x i.castSucc
    have he : Fin.snoc y (x (Fin.last (n + 1))) = x := by
      funext i
      induction i using Fin.lastCases <;> simp [y]
    simpa only [he] using pieri_step q t ht lam hl y _ u (hx (Fin.last (n + 1)))
      (fun mu hm => ih mu hm y fun i => hx i.castSucc)

/-- Increase the selected rows by one, as in the vertical strips of
Borodin–Corwin `piereEqn`. -/
def verticalPieriParts (mu : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) : ℕ :=
  mu i + if i ∈ S then 1 else 0

/-- The vertical-strip coefficient in Borodin–Corwin `piereFormPrime`,
extended by zero when the increment fails to be a partition. -/
def verticalPieriWeight (q : QParameter) (t : TParameter) (mu : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) : ℂ :=
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let nu := verticalPieriParts mu S
  if Antitone nu then
    ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      let d := nu i - nu j
      let b := j.val - i.val
      if i < j ∧ i ∉ S ∧ j ∈ S then
        ((1 - Q ^ (mu i - mu j) * T ^ (b - 1)) * (1 - Q ^ d * T ^ (b + 1))) /
          ((1 - Q ^ (mu i - mu j) * T ^ b) * (1 - Q ^ d * T ^ b))
      else 1
  else 0

/-- Evaluate the tableau polynomial in Borodin–Corwin `7.13'`,
using zero for invalid shapes in the vertical Pieri sum. -/
def verticalPieriValue (q : QParameter) (t : TParameter) (mu : Fin (n + 1) → ℕ)
    (x : Fin (n + 1) → ℂ) : ℂ :=
  if h : Antitone mu then eval x (macdonaldPPoly n q t ⟨mu, h⟩) else 0

-- The definitions above expose the same formulas as the private rank-induction interface.
/-- The vertical Pieri rule in Borodin–Corwin `piereEqn` and `piereFormPrime`
on nonzero coordinates and at positive `t`. -/
theorem macdonald_tableau_pieri (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (hl : Antitone lam) (x : Fin (n + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0) (u : ℂ) :
    (∏ i, (1 + u * x i)) * verticalPieriValue q t lam x =
      ∑ S ∈ univ.powerset, u ^ S.card * verticalPieriWeight q t lam S *
        verticalPieriValue q t (verticalPieriParts lam S) x :=
  tableau_pieri q t ht lam hl x hx u

end

end PathLaws.Macdonald
