module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate

/-! The upper-strip interlacing inequalities and the forced Cauchy poles
for Borodin–Corwin `piereEqn`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {n : ℕ}

private lemma interlaces_increment_iff (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (S : Finset (Fin (n + 1))) :
    Interlaces nu (incrementParts lam S) ↔
      (∀ j, nu j = lam j.castSucc + 1 → j.castSucc ∈ S) ∧
        ∀ j, nu j = lam j.succ → j.succ ∉ S := by
  constructor
  · intro h
    constructor
    · intro j hj
      by_contra h'
      have e := (h j).1
      simp [incrementParts, h', hj] at e
    · intro j hj h'
      have e := (h j).2
      simp [incrementParts, h', hj] at e
  · rintro ⟨hu, hd⟩ j
    have h₁ := (hb j).1
    have h₂ := (hb j).2
    constructor
    · by_cases hj : j.castSucc ∈ S
      · simpa [incrementParts, hj] using h₂
      · have he : nu j ≠ lam j.castSucc + 1 := fun e => hj (hu j e)
        simp [incrementParts, hj]
        omega
    · by_cases hj : j.succ ∈ S
      · have he : nu j ≠ lam j.succ := fun e => hd j e hj
        simp [incrementParts, hj]
        omega
      · simpa [incrementParts, hj] using h₁

private lemma interlaced_upper_antitone (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ)
    (h : Interlaces nu lam) : Antitone lam :=
  Fin.antitone_iff_succ_le.mpr fun j => (h j).2.trans (h j).1

private lemma spectral_monomial_eq_iff (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    {a b k l : ℕ} (h : b ≤ a) (h' : l ≤ k) :
    ((q.1 : ℂ) ^ a * (t.1 : ℂ) ^ k = (q.1 : ℂ) ^ b * (t.1 : ℂ) ^ l) ↔ a = b ∧ k = l := by
  constructor
  · intro e
    by_contra he
    have hs : b < a ∨ l < k := by omega
    have hlt := spectral_monomial_lt q t ht h h' hs
    exact hlt.ne (by exact_mod_cast e)
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma selectedX_mul_mark (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    (if i ∈ S then (t.1 : ℂ) else 1) *
        selectedX ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) lam) S i =
      spectral (q.1 : ℂ) (t.1 : ℂ) (incrementParts lam S) i := by
  by_cases hi : i ∈ S
  · have hT : (t.1 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [selectedX, spectral_increment, hi, ite_true, div_div_eq_mul_div]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hT, mul_comm]
  · simp [selectedX, spectral_increment, hi]

-- A pole occurs exactly at a forced mark or at a forced absence of a mark.
private lemma columnPole_iff (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) (h : Interlaces nu (incrementParts lam S))
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (i : Fin (n + 1)) (j : Fin n) :
    selectedX ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) lam) S i =
      spectral (q.1 : ℂ) (t.1 : ℂ) nu j ↔
      (i = j.castSucc ∧ nu j = lam j.castSucc + 1) ∨ (i = j.succ ∧ nu j = lam j.succ) := by
  let b : ℕ := if i ∈ S then 1 else 0
  let d := incrementParts lam S
  let x := selectedX ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) lam) S
  have hT : (t.1 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hbne : (t.1 : ℂ) ^ b ≠ 0 := pow_ne_zero _ hT
  have h₁ : (t.1 : ℂ) ^ b * x i = (q.1 : ℂ) ^ d i * (t.1 : ℂ) ^ (n - i.val) := by
    by_cases hi : i ∈ S <;>
      simpa only [x, d, b, hi, ite_true, ite_false, pow_zero, pow_one, spectral, Nat.add_sub_cancel] using
        selectedX_mul_mark q t ht lam S i
  have h₂ : (t.1 : ℂ) ^ b * spectral (q.1 : ℂ) (t.1 : ℂ) nu j =
      (q.1 : ℂ) ^ nu j * (t.1 : ℂ) ^ (n - 1 - j.val + b) := by
    simp only [spectral, pow_add]
    ring
  have heq : (x i = spectral (q.1 : ℂ) (t.1 : ℂ) nu j) ↔
      (q.1 : ℂ) ^ d i * (t.1 : ℂ) ^ (n - i.val) =
        (q.1 : ℂ) ^ nu j * (t.1 : ℂ) ^ (n - 1 - j.val + b) := by
    rw [← h₁, ← h₂]
    exact (mul_right_inj' hbne).symm
  have hb₁ : b ≤ 1 := by by_cases hi : i ∈ S <;> simp [b, hi]
  have hd := interlaced_upper_antitone _ _ h
  have hparts : d i = nu j ∧ n - i.val = n - 1 - j.val + b ↔
      (i = j.castSucc ∧ nu j = lam j.castSucc + 1) ∨ (i = j.succ ∧ nu j = lam j.succ) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨hpart, hdeg⟩
      change lam i + b = nu j at hpart
      by_cases hi : i ∈ S
      · have hb' : b = 1 := by simp [b, hi]
        have e : i = j.castSucc := Fin.ext (by simpa only [Fin.val_castSucc] using (show i.val = j.val by omega))
        exact Or.inl ⟨e, by rw [← e, ← hpart, hb']⟩
      · have hb' : b = 0 := by simp [b, hi]
        have e : i = j.succ := Fin.ext (by simpa only [Fin.val_succ] using (show i.val = j.val + 1 by omega))
        exact Or.inr ⟨e, by rw [← e, ← hpart, hb', add_zero]⟩
    · obtain ⟨hu, hh⟩ := (interlaces_increment_iff lam nu hb S).mp h
      rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
      · simp only [d, b, incrementParts, hu j he, ite_true, he, Fin.val_castSucc, true_and]
        omega
      · simp only [d, b, incrementParts, hh j he, ite_false, he, add_zero, Fin.val_succ, true_and]
        omega
  change (x i = _) ↔ _
  rw [heq, ← hparts]
  by_cases hi : i ≤ j.castSucc
  · have hival : i.val ≤ j.val := hi
    have hdeg : n - 1 - j.val + b ≤ n - i.val := by omega
    exact spectral_monomial_eq_iff q t ht ((h j).1.trans (hd hi)) hdeg
  · have hj : j.succ ≤ i := by
      change j.val + 1 ≤ i.val
      have e := lt_of_not_ge hi
      change j.val < i.val at e
      omega
    have hdeg : n - i.val ≤ n - 1 - j.val + b := by
      change j.val + 1 ≤ i.val at hj
      omega
    rw [eq_comm]
    exact (spectral_monomial_eq_iff q t ht ((hd hj).trans (h j).2) hdeg).trans
      (and_congr eq_comm eq_comm)

private lemma selectedX_injective (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (hl : Antitone lam)
    (S : Finset (Fin (n + 1))) (h : Antitone (incrementParts lam S)) :
    Function.Injective (selectedX ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) lam) S) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := selectedX (T / Q) (spectral Q T lam) S
  let d := incrementParts lam S
  let r (i : Fin (n + 1)) : ℕ := n - i.val + if i ∈ S then 0 else 1
  have he (i : Fin (n + 1)) : T * x i = Q ^ d i * T ^ r i := by
    by_cases hi : i ∈ S
    · simpa only [hi, ite_true, spectral, r, add_zero, Nat.add_sub_cancel] using
        selectedX_mul_mark q t ht lam S i
    · simp only [x, d, r, hi, selectedX, spectral, ite_false, incrementParts, add_zero,
        Nat.add_sub_cancel, pow_succ]
      ring
  have hne (i j : Fin (n + 1)) (hij : i < j) : x i ≠ x j := by
    have h₁ : r j ≤ r i := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [r, hi, hj] <;> omega
    have h₂ : d j < d i ∨ r j < r i := by
      by_cases hj : j ∈ S
      · exact Or.inr (by by_cases hi : i ∈ S <;> simp [r, hi, hj] <;> omega)
      by_cases hi : i ∈ S
      · have hij' := hl hij.le
        exact Or.inl (by simp [d, incrementParts, hi, hj]; omega)
      · exact Or.inr (by simp [r, hi, hj]; omega)
    have hreal := spectral_monomial_lt q t ht (h hij.le) h₁ h₂
    intro e
    have hcx := congrArg (T * ·) e
    rw [he i, he j] at hcx
    dsimp only [Q, T, d] at hcx
    exact hreal.ne (by exact_mod_cast hcx)
  intro i j he'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hne i j hij he').elim
  · rfl
  · exact (hne j i hji he'.symm).elim

private lemma columnDeterminant_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (m : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hm : m ∉ S)
    (h : Interlaces nu (incrementParts lam S)) (h' : Interlaces nu (incrementParts lam (insert m S))) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let D := fun U : Finset (Fin (n + 1)) => (borderedCauchy (selectedX a x U) y (forcedRows a lam nu)).det
    columnStripWeight q t nu lam (insert m S) h' * D S =
      columnStripWeight q t nu lam S h * D (insert m S) := by
  let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
  let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
  let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
  have hU := ((interlaces_increment_iff lam nu hb S).mp h).1
  have hL := ((interlaces_increment_iff lam nu hb (insert m S)).mp h').2
  have hnot (j : Fin n) :
      ¬ ((m = j.castSucc ∧ nu j = lam j.castSucc + 1) ∨ (m = j.succ ∧ nu j = lam j.succ)) := by
    rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact hm (he.symm ▸ hU j h)
    · exact hL j h (mem_insert.mpr (Or.inl he.symm))
  -- A legal addition cannot move a column supporting a forced row.
  have hforced (j : Fin n) (i : Fin (n + 1)) (c : ℂ) (he : forcedRows a lam nu j = some (i, c)) : i ≠ m := by
    intro hi
    subst i
    unfold forcedRows at he
    split at he
    · exact hnot j (Or.inl ⟨(congrArg Prod.fst (Option.some.inj he)).symm, by assumption⟩)
    · split at he
      · exact hnot j (Or.inr ⟨(congrArg Prod.fst (Option.some.inj he)).symm, by assumption⟩)
      · contradiction
  have hc (j : Fin n) : admissibleRow (selectedX a x S) (y j) (forcedRows a lam nu j) := by
    unfold forcedRows
    split
    · rename_i hU'
      exact (columnPole_iff q t ht nu lam S h hb j.castSucc j).mpr (Or.inl ⟨rfl, hU'⟩)
    · rename_i hU'
      split
      · rename_i hL'
        exact (columnPole_iff q t ht nu lam S h hb j.succ j).mpr (Or.inr ⟨rfl, hL'⟩)
      · rename_i hL'
        intro i he
        exact ((columnPole_iff q t ht nu lam S h hb i j).mp he).elim (fun h => hU' h.2) (fun h => hL' h.2)
  have hA := interlaced_upper_antitone _ _ h
  have hA' := interlaced_upper_antitone _ _ h'
  have hxc (i : Fin (n + 1)) (hi : i ≠ m) : x m ≠ selectedX a x S i := by
    have e := selectedX_injective q t ht lam hl S hA
    rw [← show selectedX a x S m = x m by simp [selectedX, hm], e.ne_iff]
    exact hi.symm
  -- The pole criterion rules out collisions at the new column as well.
  have hyc (j : Fin n) : x m / a ≠ y j := by
    have hnot' := (columnPole_iff q t ht nu lam (insert m S) h' hb m j).not.mpr (hnot j)
    simpa only [selectedX, mem_insert_self, ite_true] using hnot'
  exact columnWeight_matches_det_on_insert q t ht nu lam m S hm h h' hA hA'
    (forcedRows a lam nu) hforced a rfl x rfl y rfl hc hxc hyc

end
end PathLaws.Macdonald
