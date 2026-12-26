module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.Determinants
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate

/-! Row and column selections in the bordered determinant for
Borodin–Corwin `piereEqn` and `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private def stripColumn (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (mark : Bool) (j : Fin n) (i : Fin (n + 1)) : K :=
  if nu j = lam j.castSucc + 1 then
    if mark ∧ i = j.castSucc then 1 else 0
  else if nu j = lam j.succ then
    if ¬mark ∧ i = j.succ then 1 else 0
  else (x i - if mark then a * y j else y j)⁻¹

private def stripMatrix (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (mark : Bool) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.snoc (stripColumn a x y lam nu mark) (fun _ => 1))

private def scaledStripMatrix (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.snoc (fun j i => a * stripColumn a x y lam nu true j i) (fun _ => 1))

-- At a forced endpoint the only admissible row is supported at the pole.
private lemma stripRowMatrix (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (S : Finset (Fin n))
    (hu : ∀ j, nu j = lam j.castSucc + 1 → j ∈ S)
    (hd : ∀ j, nu j = lam j.succ → j ∉ S) :
    Matrix.of ((S.map Fin.castSuccEmb).piecewise (stripMatrix a x y lam nu true)
      (stripMatrix a x y lam nu false)) =
      borderedCauchy x (selectedY a y S) (forcedRows 1 lam nu) := by
  ext j i
  induction j using Fin.lastCases with
  | last =>
    have he : Fin.last n ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    simp [Finset.piecewise, he, stripMatrix, borderedCauchy]
  | cast j =>
    have he : j.castSucc ∈ S.map Fin.castSuccEmb ↔ j ∈ S := by
      change Fin.castSuccEmb j ∈ _ ↔ _
      simp
    simp only [of_apply, Finset.piecewise, he, stripMatrix, borderedCauchy, Fin.snoc_castSucc]
    by_cases hj : nu j = lam j.castSucc + 1
    · simp [stripColumn, forcedRows, cauchyEntry, hj, hu j hj]
    · by_cases hj' : nu j = lam j.succ
      · have hb : lam j.succ ≠ lam j.castSucc + 1 := hj' ▸ hj
        simp [stripColumn, forcedRows, cauchyEntry, hj', hb, hd j hj']
      · by_cases hs : j ∈ S <;> simp [stripColumn, forcedRows, cauchyEntry, selectedY, hj, hj', hs]

-- After transposing, selecting a scaled column divides its center by a.
private lemma stripColumnMatrix (a : K) (ha : a ≠ 0) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (S : Finset (Fin (n + 1)))
    (hu : ∀ j, nu j = lam j.castSucc + 1 → j.castSucc ∈ S)
    (hd : ∀ j, nu j = lam j.succ → j.succ ∉ S) :
    (Matrix.of (S.piecewise (scaledStripMatrix a x y lam nu)ᵀ
      (stripMatrix a x y lam nu false)ᵀ))ᵀ =
      borderedCauchy (selectedX a x S) y (forcedRows a lam nu) := by
  ext j i
  induction j using Fin.lastCases with
  | last =>
    by_cases hi : i ∈ S <;>
      simp [Finset.piecewise, hi, stripMatrix, scaledStripMatrix, borderedCauchy]
  | cast j =>
    have hscale : (x i / a - y j)⁻¹ = a * (x i - a * y j)⁻¹ := by
      rw [sub_div_centre _ _ _ ha, inv_div, div_eq_mul_inv]
    simp only [transpose_apply, of_apply, Finset.piecewise, scaledStripMatrix, stripMatrix,
      borderedCauchy, Fin.snoc_castSucc]
    by_cases hj : nu j = lam j.castSucc + 1
    · by_cases hi : i = j.castSucc
      · subst i; simp [stripColumn, forcedRows, cauchyEntry, hj, hu j hj]
      · by_cases hs : i ∈ S <;> simp [stripColumn, forcedRows, cauchyEntry, hj, hi, hs]
    · by_cases hj' : nu j = lam j.succ
      · have hb : lam j.succ ≠ lam j.castSucc + 1 := hj' ▸ hj
        by_cases hi : i = j.succ
        · subst i; simp [stripColumn, forcedRows, cauchyEntry, hj', hb, hd j hj']
        · by_cases hs : i ∈ S <;> simp [stripColumn, forcedRows, cauchyEntry, hj', hb, hs, hi]
      · by_cases hs : i ∈ S <;>
          simp [stripColumn, forcedRows, cauchyEntry, selectedX, hj, hj', hs, hscale]

-- A forbidden row choice produces an entire zero row.
private lemma stripRow_invalid_det (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (S : Finset (Fin n))
    (hl : Antitone lam)
    (h : ¬ ((∀ j, nu j = lam j.castSucc + 1 → j ∈ S) ∧
      ∀ j, nu j = lam j.succ → j ∉ S)) :
    (Matrix.of ((S.map Fin.castSuccEmb).piecewise (stripMatrix a x y lam nu true)
      (stripMatrix a x y lam nu false))).det = 0 := by
  rw [not_and_or] at h
  push Not at h
  rcases h with ⟨j, hj, hs⟩ | ⟨j, hj, hs⟩
  · apply det_eq_zero_of_row_eq_zero j.castSucc
    intro i
    have hh : j.castSucc ∉ S.map Fin.castSuccEmb := by
      change Fin.castSuccEmb j ∉ _
      simpa using hs
    simp [Finset.piecewise, hh, stripMatrix, stripColumn, hj]
  · apply det_eq_zero_of_row_eq_zero j.castSucc
    intro i
    have hh : j.castSucc ∈ S.map Fin.castSuccEmb := by
      change Fin.castSuccEmb j ∈ _
      simpa using hs
    have hu : lam j.succ ≠ lam j.castSucc + 1 := by
      have h₁ := hl (Fin.castSucc_lt_succ_iff.mpr (le_rfl : j ≤ j)).le
      omega
    simp [Finset.piecewise, hh, stripMatrix, stripColumn, hu, hj]

-- A forbidden column choice removes the sole entry of a forced row.
private lemma stripColumn_invalid_det (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (S : Finset (Fin (n + 1)))
    (hl : Antitone lam)
    (h : ¬ ((∀ j, nu j = lam j.castSucc + 1 → j.castSucc ∈ S) ∧
      ∀ j, nu j = lam j.succ → j.succ ∉ S)) :
    (Matrix.of (S.piecewise (scaledStripMatrix a x y lam nu)ᵀ
      (stripMatrix a x y lam nu false)ᵀ)).det = 0 := by
  rw [← det_transpose]
  rw [not_and_or] at h
  push Not at h
  rcases h with ⟨j, hj, hs⟩ | ⟨j, hj, hs⟩
  · apply det_eq_zero_of_row_eq_zero j.castSucc
    intro i
    by_cases hi : i ∈ S
    · have he : i ≠ j.castSucc := fun e => hs (e ▸ hi)
      simp [Finset.piecewise, hi, scaledStripMatrix, stripColumn, hj, he]
    · simp [Finset.piecewise, hi, stripMatrix, stripColumn, hj]
  · apply det_eq_zero_of_row_eq_zero j.castSucc
    intro i
    have hu : lam j.succ ≠ lam j.castSucc + 1 := by
      have h₁ := hl (Fin.castSucc_lt_succ_iff.mpr (le_rfl : j ≤ j)).le
      omega
    by_cases hi : i ∈ S
    · simp [Finset.piecewise, hi, scaledStripMatrix, stripColumn, hu, hj]
    · have he : i ≠ j.succ := fun e => hi (e.symm ▸ hs)
      simp [Finset.piecewise, hi, stripMatrix, stripColumn, hu, hj, he]

private lemma borderedCauchy_det_ne_zero (x : Fin (n + 1) → K) (y : Fin n → K)
    (p : Fin n → Option (Fin (n + 1) × K))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hp : ∀ j, admissibleRow x (y j) (p j)) (hc : ∀ j i c, p j = some (i, c) → c ≠ 0) :
    (borderedCauchy x y p).det ≠ 0 := by
  let k := Fin.last n
  let Y : Fin (n + 1) → K := Fin.snoc y 0
  let C : Fin (n + 1) → K := Fin.snoc (fun j => if (p j).isNone then 1 else 0) 0
  have hy' : Set.InjOn Y ↑(univ.erase k) := by
    intro i hi j hj he
    induction i using Fin.lastCases with
    | last => exact (ne_of_mem_erase hi rfl).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (ne_of_mem_erase hj rfl).elim
      | cast j =>
        exact congrArg Fin.castSucc (hy (by simpa only [Y, Fin.snoc_castSucc] using he))
  refine det_reference_ne_zero k (borderedCauchy x y p) x Y C hx hy' (by simp [k, borderedCauchy]) ?_ ?_
  · intro j hj i
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      simpa only [Y, C, borderedCauchy, of_apply, Fin.snoc_castSucc] using
        cauchyEntry_mul x (y j) (p j) i (hp j)
  · intro j hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      rcases e : p j with _ | ⟨i, c⟩
      · have hne : x 0 ≠ y j := by
          have h := hp j
          rw [e] at h
          exact h 0
        exact ⟨0, by simp [borderedCauchy, cauchyEntry, e, sub_ne_zero.mpr hne]⟩
      · exact ⟨i, by simp [borderedCauchy, cauchyEntry, e, hc j i c e]⟩

-- Each selected row contributes exactly one scalar a to the determinant.
private lemma stripRow_scaled_det (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (S : Finset (Fin n)) :
    (Matrix.of ((S.map Fin.castSuccEmb).piecewise (scaledStripMatrix a x y lam nu)
      (stripMatrix a x y lam nu false))).det =
      a ^ S.card * (Matrix.of ((S.map Fin.castSuccEmb).piecewise (stripMatrix a x y lam nu true)
        (stripMatrix a x y lam nu false))).det := by
  let U := S.map Fin.castSuccEmb
  let u : Fin (n + 1) → K := fun j => if j ∈ U then a else 1
  let M := Matrix.of (U.piecewise (stripMatrix a x y lam nu true) (stripMatrix a x y lam nu false))
  have hM : Matrix.of (U.piecewise (scaledStripMatrix a x y lam nu) (stripMatrix a x y lam nu false)) =
      Matrix.of (fun j i => u j * M j i) := by
    ext j i
    induction j using Fin.lastCases with
    | last =>
      have hj : Fin.last n ∉ U := by simp [U, Fin.castSucc_ne_last]
      simp [u, M, Finset.piecewise, hj, stripMatrix]
    | cast j =>
      by_cases hj : j.castSucc ∈ U <;> simp [u, M, Finset.piecewise, hj, stripMatrix, scaledStripMatrix]
  change _ = a ^ S.card * M.det
  rw [hM, det_mul_column]
  have hp : ∏ i, u i = a ^ S.card := by
    simp only [u, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, U, card_map]
  rw [hp]

private def forcedUpperSet (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter (fun j => nu j = lam j.castSucc + 1)

private lemma ref_determinants_eq (a : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) :
    let J := forcedUpperSet lam nu
    let J' := J.map Fin.castSuccEmb
    let A := stripMatrix a x y lam nu false
    let C := scaledStripMatrix a x y lam nu
    (Matrix.of (J'.piecewise C A)).det = (Matrix.of (J'.piecewise Cᵀ Aᵀ)).det := by
  intro J J' A C
  have hJ (j : Fin (n + 1)) (hj : j ∈ J') : ∃ i : Fin n, i.castSucc = j ∧ nu i = lam i.castSucc + 1 := by
    obtain ⟨i, hi, e⟩ := mem_map.mp hj
    exact ⟨i, e, (mem_filter.mp hi).2⟩
  apply det_reference_eq
  · intro j hj i
    obtain ⟨k, rfl, hk⟩ := hJ j hj
    simp [A, stripMatrix, stripColumn, hk]
  · intro j hj i hi
    obtain ⟨k, rfl, hk⟩ := hJ j hj
    simp [C, scaledStripMatrix, stripColumn, hk, hi]

-- Local ratios determine the coefficient on a Boolean interval of strip
-- selections from its value on the forced reference selection.
private lemma ratio_eq_on_interval {ι : Type*} [DecidableEq ι] (J S : Finset ι)
    (hJS : J ⊆ S) (W D : Finset ι → K)
    (hne : ∀ U, J ⊆ U → U ⊆ S → D U ≠ 0)
    (hstep : ∀ U, J ⊆ U → U ⊆ S → ∀ i ∈ S, i ∉ U →
      W (insert i U) * D U = W U * D (insert i U)) :
    W S * D J = W J * D S := by
  have hAux (T : Finset ι) (hT : T ⊆ S \ J) : W (J ∪ T) * D J = W J * D (J ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      have hi' := mem_sdiff.mp (hT (mem_insert_self ..))
      have hT' : T ⊆ S \ J := fun j hj => hT (mem_insert_of_mem hj)
      have hJU : J ⊆ J ∪ T := subset_union_left
      have hUS : J ∪ T ⊆ S := union_subset hJS (hT'.trans sdiff_subset)
      have hiU : i ∉ J ∪ T := by simp [hi, hi'.2]
      have he := hstep (J ∪ T) hJU hUS i hi'.1 hiU
      have hd := hne (J ∪ T) hJU hUS
      rw [union_insert]
      apply mul_right_cancel₀ hd
      linear_combination D J * he + D (insert i (J ∪ T)) * ih hT'
  simpa only [union_sdiff_of_subset hJS] using hAux (S \ J) Subset.rfl

end
end PathLaws.Macdonald
