module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.MatrixStrip
import all PathLaws.Macdonald.BranchingParts.ColumnPoles

/-! Determinant normalization along admissible strips for Borodin–Corwin
`piereEqn`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {n : ℕ}

private lemma spectral_injective (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin n → ℕ) (hl : Antitone lam) :
    Function.Injective (spectral (q.1 : ℂ) (t.1 : ℂ) lam) := by
  have hne (i j : Fin n) (hij : i < j) :
      spectral (q.1 : ℂ) (t.1 : ℂ) lam i ≠ spectral (q.1 : ℂ) (t.1 : ℂ) lam j := by
    have hr : n - 1 - j.val < n - 1 - i.val := by omega
    have hlt := spectral_monomial_lt q t ht (hl hij.le) hr.le (Or.inr hr)
    unfold spectral
    exact_mod_cast hlt.ne
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hne i j hij he).elim
  · rfl
  · exact (hne j i hji he.symm).elim

private def rowCoefficient (q : QParameter) (t : TParameter) (nu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin n)) : ℂ := by
  classical
  exact if h : Interlaces (decrementParts nu S) lam ∧ ∀ j ∈ S, 0 < nu j then
    rowStripWeight q t nu lam S h.1 else 0

private def columnCoefficient (q : QParameter) (t : TParameter) (nu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) : ℂ := by
  classical
  exact if h : Interlaces nu (incrementParts lam S) then columnStripWeight q t nu lam S h else 0

private lemma rowCoefficient_eq_det (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (S : Finset (Fin n)) :
    let J := forcedUpperSet lam nu
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let A := stripMatrix a x y lam nu false
    let C := scaledStripMatrix a x y lam nu
    let D := fun U : Finset (Fin n) => (Matrix.of ((U.map Fin.castSuccEmb).piecewise C A)).det
    rowCoefficient q t nu lam S * D J = rowCoefficient q t nu lam J * D S := by
  classical
  intro J a x y A C D
  have ha : a ≠ 0 := by
    change (t.1 : ℂ) / (q.1 : ℂ) ≠ 0
    exact div_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast q.2.1.ne')
  let V := fun U : Finset (Fin n) =>
    (∀ j, nu j = lam j.castSucc + 1 → j ∈ U) ∧ ∀ j, nu j = lam j.succ → j ∉ U
  have hval (U : Finset (Fin n)) :
      V U ↔ Interlaces (decrementParts nu U) lam ∧ ∀ j ∈ U, 0 < nu j :=
    (interlaces_decrement_iff lam nu hb U).symm
  have hD (U : Finset (Fin n)) (hU : V U) :
      D U = a ^ U.card * (borderedCauchy x (selectedY a y U) (forcedRows 1 lam nu)).det := by
    change (Matrix.of ((U.map Fin.castSuccEmb).piecewise C A)).det = _
    rw [stripRow_scaled_det, stripRowMatrix a x y lam nu U hU.1 hU.2]
  -- On valid strips add the free marks to the forced set, matching each
  -- weight ratio with its determinant pivot. Invalid choices kill both sides.
  by_cases hs : V S
  · have hJS : J ⊆ S := fun j hj => hs.1 j (mem_filter.mp hj).2
    have hValid (U : Finset (Fin n)) (hJU : J ⊆ U) (hUS : U ⊆ S) : V U :=
      ⟨fun j hj => hJU (mem_filter.mpr ⟨mem_univ _, hj⟩), fun j hj he => hs.2 j hj (hUS he)⟩
    apply ratio_eq_on_interval J S hJS
    · intro U hJU hUS
      have hU := hValid U hJU hUS
      obtain ⟨hi, hp⟩ := (hval U).mp hU
      rw [hD U hU]
      refine mul_ne_zero (pow_ne_zero _ ha) (borderedCauchy_det_ne_zero _ _ _
        (spectral_injective q t ht lam hl) (selectedY_injective q t ht nu lam hn hl U hi hp)
        (forcedRows_admissible q t ht lam nu hl hb U hU.1 hU.2 1) ?_)
      intro j i c hj
      unfold forcedRows at hj
      split at hj
      · exact by
                have hval' := (congrArg Prod.snd (Option.some.inj hj))
                exact fun hzero => one_ne_zero (hval'.trans hzero)
      · split at hj
        · exact by
                have hval' := (congrArg Prod.snd (Option.some.inj hj))
                exact fun hzero => one_ne_zero (hval'.trans hzero)
        · contradiction
    · intro U hJU hUS i hi hiU
      have hU := hValid U hJU hUS
      have hU' := hValid (insert i U) (hJU.trans (subset_insert ..)) (insert_subset hi hUS)
      have hh := (hval U).mp hU
      have hh' := (hval (insert i U)).mp hU'
      rw [hD U hU, hD (insert i U) hU']
      simp only [rowCoefficient, dite_eq_left hh, dite_eq_left hh']
      exact rowDeterminant_insert q t ht nu lam hn hl hb i U hiU hh.1 hh.2 hh'.1 hh'.2
  · have hW : rowCoefficient q t nu lam S = 0 := by
      simp only [rowCoefficient, dite_eq_right (fun h => hs ((hval S).mpr h))]
    have he := stripRow_invalid_det a x y lam nu S hl hs
    have hzero : D S = 0 := by
      change (Matrix.of ((S.map Fin.castSuccEmb).piecewise C A)).det = 0
      rw [stripRow_scaled_det, he, mul_zero]
    rw [hW, hzero, zero_mul, mul_zero]

private lemma columnCoefficient_eq_det (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (S : Finset (Fin (n + 1))) :
    let J := (forcedUpperSet lam nu).map Fin.castSuccEmb
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let A := stripMatrix a x y lam nu false
    let C := scaledStripMatrix a x y lam nu
    let D := fun U : Finset (Fin (n + 1)) => (Matrix.of (U.piecewise Cᵀ Aᵀ)).det
    columnCoefficient q t nu lam S * D J = columnCoefficient q t nu lam J * D S := by
  classical
  intro J a x y A C D
  have ha : a ≠ 0 := by
    change (t.1 : ℂ) / (q.1 : ℂ) ≠ 0
    exact div_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast q.2.1.ne')
  let V := fun U : Finset (Fin (n + 1)) =>
    (∀ j, nu j = lam j.castSucc + 1 → j.castSucc ∈ U) ∧
      ∀ j, nu j = lam j.succ → j.succ ∉ U
  have hval (U : Finset (Fin (n + 1))) : V U ↔ Interlaces nu (incrementParts lam U) :=
    (interlaces_increment_iff lam nu hb U).symm
  have hD (U : Finset (Fin (n + 1))) (hU : V U) :
      D U = (borderedCauchy (selectedX a x U) y (forcedRows a lam nu)).det := by
    change (Matrix.of (U.piecewise Cᵀ Aᵀ)).det = _
    rw [← det_transpose (Matrix.of (U.piecewise Cᵀ Aᵀ)), stripColumnMatrix a ha x y lam nu U hU.1 hU.2]
  -- On valid strips add the free marks to the forced set, matching each
  -- weight ratio with its determinant pivot. Invalid choices kill both sides.
  by_cases hs : V S
  · have hJS : J ⊆ S := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact hs.1 i (mem_filter.mp hi).2
    have hValid (U : Finset (Fin (n + 1))) (hJU : J ⊆ U) (hUS : U ⊆ S) : V U := by
      refine ⟨fun j hj => hJU ?_, fun j hj he => hs.2 j hj (hUS he)⟩
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
    apply ratio_eq_on_interval J S hJS
    · intro U hJU hUS
      have hU := hValid U hJU hUS
      have hh := (hval U).mp hU
      rw [hD U hU]
      refine borderedCauchy_det_ne_zero _ _ _
        (selectedX_injective q t ht lam hl U (interlaced_upper_antitone _ _ hh))
        (spectral_injective q t ht nu hn) ?_ ?_
      · intro j
        unfold forcedRows
        split
        · rename_i he
          exact (columnPole_iff q t ht nu lam U hh hb j.castSucc j).mpr (Or.inl ⟨rfl, he⟩)
        · rename_i he
          split
          · rename_i he'
            exact (columnPole_iff q t ht nu lam U hh hb j.succ j).mpr (Or.inr ⟨rfl, he'⟩)
          · rename_i he'
            intro i hp
            exact ((columnPole_iff q t ht nu lam U hh hb i j).mp hp).elim (fun h => he h.2) (fun h => he' h.2)
      · intro j i c hj
        unfold forcedRows at hj
        split at hj
        · exact by
                have hval' := (congrArg Prod.snd (Option.some.inj hj))
                exact fun hzero => ha (hval'.trans hzero)
        · split at hj
          · exact by
                have hval' := (congrArg Prod.snd (Option.some.inj hj))
                exact fun hzero => one_ne_zero (hval'.trans hzero)
          · contradiction
    · intro U hJU hUS i hi hiU
      have hU := hValid U hJU hUS
      have hU' := hValid (insert i U) (hJU.trans (subset_insert ..)) (insert_subset hi hUS)
      have hh := (hval U).mp hU
      have hh' := (hval (insert i U)).mp hU'
      rw [hD U hU, hD (insert i U) hU']
      simp only [columnCoefficient, dite_eq_left hh, dite_eq_left hh']
      exact columnDeterminant_insert q t ht nu lam hl hb i U hiU hh hh'
  · have hW : columnCoefficient q t nu lam S = 0 := by
      simp only [columnCoefficient, dite_eq_right (fun h => hs ((hval S).mpr h))]
    rw [hW, show D S = 0 from stripColumn_invalid_det a x y lam nu S hl hs, zero_mul, mul_zero]

end
end PathLaws.Macdonald
