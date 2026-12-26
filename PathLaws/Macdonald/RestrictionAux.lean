module

public import PathLaws.Macdonald.Givental

/-! Separating the last row in the finite Macdonald tableau formula. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators Classical

noncomputable section

private abbrev ArrayFor {N : ℕ} (lam : QPartition N) :=
  (Σ k : Fin N, Fin (k.val + 1)) → Fin (lam.1 0 + 1)

private def entry {N : ℕ} {lam : QPartition N} (a : ArrayFor lam)
    (k : Fin (N + 1)) (i : Fin (k.val + 1)) : ℕ :=
  if h : k.val < N then (a ⟨⟨k.val, h⟩, i⟩).val
  else lam.1 ⟨i.val, by omega⟩

private def tableaux {N : ℕ} (lam : QPartition N) : Finset (ArrayFor lam) :=
  Finset.univ.filter fun a => ∀ k : Fin N, Interlaces (entry a k.castSucc) (entry a k.succ)

private abbrev Tableau {N : ℕ} (lam : QPartition N) := ↥(tableaux lam)

private theorem tableau_interlaces {N : ℕ} {lam : QPartition N} (a : Tableau lam) (k : Fin N) :
    Interlaces (entry a.1 k.castSucc) (entry a.1 k.succ) :=
  (Finset.mem_filter.mp a.2).2 k

@[simp] private theorem entry_castSucc {N : ℕ} {lam : QPartition N} (a : ArrayFor lam)
    (k : Fin N) (i : Fin (k.val + 1)) : entry a k.castSucc i = (a ⟨k, i⟩).val := by
  simp [entry, k.isLt]

@[simp] private theorem entry_last {N : ℕ} {lam : QPartition N} (a : ArrayFor lam) :
    entry a (Fin.last N) = lam.1 := by
  funext i
  simp [entry]

private def penultimate {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) : QPartition N :=
  ⟨entry a.1 (Fin.last N).castSucc, by
    rw [Fin.antitone_iff_succ_le]
    intro i
    have h := tableau_interlaces a (Fin.last N)
    exact ((h i.succ).1).trans (h i.castSucc).2⟩

private theorem interlaces_penultimate {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    Interlaces (penultimate a).1 lam.1 := by
  have h := tableau_interlaces a (Fin.last N)
  change Interlaces (penultimate a).1 (entry a.1 (Fin.last (N + 1))) at h
  simpa only [entry_last] using h

private theorem partitionSize_le_of_interlaces {N : ℕ} {mu : QPartition N}
    {lam : QPartition (N + 1)} (h : Interlaces mu.1 lam.1) :
    partitionSize mu ≤ partitionSize lam := by
  unfold partitionSize
  rw [Fin.sum_univ_castSucc (f := lam.1)]
  exact (Finset.sum_le_sum fun i _ => (h i).1).trans (Nat.le_add_right _ _)

-- An entry in a fixed column can only increase as the row index increases.
private theorem entry_le_later {N : ℕ} {lam : QPartition N} (a : Tableau lam)
    (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ N) {i : ℕ} (hi : i ≤ k) :
    entry a.1 ⟨k, by omega⟩ ⟨i, by dsimp; omega⟩ ≤
      entry a.1 ⟨l, by omega⟩ ⟨i, by dsimp; omega⟩ := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
      have hstep := (tableau_interlaces a ⟨l, by omega⟩ ⟨i, by dsimp; omega⟩).1
      exact (ih (by omega)).trans hstep

private theorem le_penultimate_first {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam)
    (x : Σ k : Fin N, Fin (k.val + 1)) :
    (a.1 ⟨x.1.castSucc, x.2⟩).val ≤ (penultimate a).1 0 := by
  have hx := x.1.isLt
  have hi := x.2.isLt
  have h := entry_le_later a x.1.val N (by omega) (by omega) (i := x.2.val) (by omega)
  -- Compare first in the same column, then with the first part of the partition.
  calc
    _ = entry a.1 x.1.castSucc.castSucc x.2 := (entry_castSucc _ _ _).symm
    _ ≤ (penultimate a).1 ⟨x.2.val, by omega⟩ := h
    _ ≤ _ := (penultimate a).2 (Fin.zero_le _)

private def lowerArray {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    ArrayFor (penultimate a) :=
  fun x => ⟨(a.1 ⟨x.1.castSucc, x.2⟩).val, Nat.lt_succ_of_le (le_penultimate_first a x)⟩

private theorem entry_lowerArray {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam)
    (k : Fin (N + 1)) : entry (lowerArray a) k = entry a.1 k.castSucc := by
  induction k using Fin.lastCases with
  | last => rw [entry_last]; rfl
  | cast i =>
      funext j
      simp only [entry_castSucc, lowerArray]

private def lowerTableau {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    Tableau (penultimate a) :=
  ⟨lowerArray a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => by
    rw [entry_lowerArray, entry_lowerArray]
    exact tableau_interlaces a k.castSucc⟩⟩

private def upperArray {N : ℕ} {lam : QPartition (N + 1)} {mu : QPartition N}
    (h : Interlaces mu.1 lam.1) (a : Tableau mu) : ArrayFor lam := fun x =>
  ⟨entry a.1 x.1 x.2, by
    have hb : mu.1 0 ≤ lam.1 0 := (h 0).1
    have hi := x.2.isLt
    have hk := x.1.isLt
    calc
      entry a.1 x.1 x.2 ≤ mu.1 ⟨x.2.val, by omega⟩ := by
        have hrow := entry_le_later a x.1.val N (by omega) (by omega)
          (i := x.2.val) (by omega)
        exact hrow.trans_eq (congrFun (entry_last a.1) _)
      _ ≤ mu.1 0 := mu.2 (Fin.zero_le _)
      _ < lam.1 0 + 1 := Nat.lt_succ_of_le hb⟩

private theorem entry_upperArray {N : ℕ} {lam : QPartition (N + 1)} {mu : QPartition N}
    (h : Interlaces mu.1 lam.1) (a : Tableau mu) (k : Fin (N + 1)) :
    entry (upperArray h a) k.castSucc = entry a.1 k := by
  funext i
  rw [entry_castSucc]
  rfl

private def upperTableau {N : ℕ} {lam : QPartition (N + 1)} {mu : QPartition N}
    (h : Interlaces mu.1 lam.1) (a : Tableau mu) : Tableau lam :=
  ⟨upperArray h a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => by
    induction k using Fin.lastCases with
    | last =>
        change Interlaces (entry (upperArray h a) (Fin.last N).castSucc)
          (entry (upperArray h a) (Fin.last (N + 1)))
        simpa only [entry_upperArray, entry_last] using h
    | cast k =>
        change Interlaces (entry (upperArray h a) k.castSucc.castSucc)
          (entry (upperArray h a) k.succ.castSucc)
        simpa only [entry_upperArray] using tableau_interlaces a k⟩⟩

private theorem penultimate_upperTableau {N : ℕ} {lam : QPartition (N + 1)} {mu : QPartition N}
    (h : Interlaces mu.1 lam.1) (a : Tableau mu) : penultimate (upperTableau h a) = mu := by
  apply Subtype.ext
  exact (entry_upperArray h a (Fin.last N)).trans (entry_last a.1)

private abbrev branchingRows {N : ℕ} (lam : QPartition (N + 1)) (d : ℕ) : Finset (QPartition N) :=
  (partitionsOfSize N d).filter fun mu => Interlaces mu.1 lam.1

private abbrev SplitTableau {N : ℕ} (lam : QPartition (N + 1)) :=
  Σ d : ↥(Finset.range (partitionSize lam + 1)),
    Σ mu : ↥(branchingRows lam d.1), Tableau mu.1

private def splitTableau {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    SplitTableau lam :=
  ⟨⟨partitionSize (penultimate a),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (partitionSize_le_of_interlaces
      (interlaces_penultimate a)))⟩,
   ⟨⟨penultimate a, Finset.mem_filter.mpr
    ⟨mem_partitionsOfSize.mpr rfl, interlaces_penultimate a⟩⟩, lowerTableau a⟩⟩

private def joinTableau {N : ℕ} {lam : QPartition (N + 1)} (s : SplitTableau lam) : Tableau lam :=
  upperTableau (Finset.mem_filter.mp s.2.1.2).2 s.2.2

private theorem join_splitTableau {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    joinTableau (splitTableau a) = a := by
  apply Subtype.ext
  funext x
  apply Fin.ext
  rcases x with ⟨k, i⟩
  change entry (lowerArray a) k i = (a.1 ⟨k, i⟩).val
  rw [entry_lowerArray, entry_castSucc]

private theorem splitTableau_ext {N : ℕ} {lam : QPartition (N + 1)}
    {s r : SplitTableau lam} (hd : s.1.val = r.1.val) (hmu : s.2.1.val = r.2.1.val)
    (ha : HEq s.2.2 r.2.2) : s = r := by
  rcases s with ⟨⟨d, hd₁⟩, ⟨mu, hmu₁⟩, a⟩
  rcases r with ⟨⟨e, hd₂⟩, ⟨nu, hmu₂⟩, b⟩
  dsimp at hd hmu ha
  subst e nu
  obtain rfl := eq_of_heq ha
  rfl

private theorem split_joinTableau {N : ℕ} {lam : QPartition (N + 1)} (s : SplitTableau lam) :
    splitTableau (joinTableau s) = s := by
  rcases s with ⟨d, mu, a⟩
  have h := (Finset.mem_filter.mp mu.2).2
  have hmu := penultimate_upperTableau h a
  have hd : partitionSize mu.1 = d.1 :=
    mem_partitionsOfSize.mp (Finset.mem_filter.mp mu.2).1
  -- Congruence in the dependent sum uses equality of the rows before comparing arrays.
  have hArray : HEq (lowerTableau (upperTableau h a)) a := by
    generalize hval : upperTableau h a = b at hmu ⊢
    have he (k : Fin N) (i : Fin (k.val + 1)) :
        (b.1 ⟨k.castSucc, i⟩).val = (a.1 ⟨k, i⟩).val := by
      rw [← hval]
      change entry a.1 k.castSucc i = _
      rw [entry_castSucc]
    clear hval h
    rcases mu with ⟨mu, hmem⟩
    change penultimate b = mu at hmu
    subst mu
    apply heq_of_eq
    apply Subtype.ext
    funext x
    exact Fin.ext (he x.1 x.2)
  refine splitTableau_ext ?_ hmu hArray
  change partitionSize (penultimate (upperTableau h a)) = d.1
  rw [hmu, hd]

private def tableauDegree {N : ℕ} {lam : QPartition N} (a : Tableau lam)
    (k : Fin (N + 1)) : ℕ :=
  (∑ i : Fin (k.val + 1), entry a.1 k i) -
    ∑ i : Fin k.val, entry a.1 ⟨k.val - 1, by omega⟩
      ⟨i.val, by change i.val < k.val - 1 + 1; omega⟩

private def tableauWeight {N : ℕ} {lam : QPartition N} (q : QParameter) (t : TParameter)
    (a : Tableau lam) : ℂ :=
  ∏ k : Fin N, macdonaldPsi q t (entry a.1 k.castSucc) (entry a.1 k.succ)
    (tableau_interlaces a k)

private def tableauMonomial {N : ℕ} {lam : QPartition N} (z : Fin (N + 1) → ℂ)
    (a : Tableau lam) : ℂ :=
  ∏ k, z k ^ tableauDegree a k

private theorem eval_macdonaldPPoly_tableaux {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition N) (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval z (macdonaldPPoly N q t lam) =
      ∑ a : Tableau lam, tableauWeight q t a * tableauMonomial z a := by
  rw [Finset.univ_eq_attach]
  change MvPolynomial.eval z (∑ a ∈ (tableaux lam).attach,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (tableauDegree a))
      (tableauWeight q t a)) = _
  simp only [map_sum, MvPolynomial.eval_monomial, tableauMonomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (z i)), Finsupp.coe_equivFunOnFinite_symm]

private theorem tableauDegree_lower {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam)
    (k : Fin (N + 1)) : tableauDegree (lowerTableau a) k = tableauDegree a k.castSucc := by
  have hrow (j : Fin (N + 1)) := entry_lowerArray a j
  simp only [tableauDegree, lowerTableau, hrow]
  rfl

private theorem tableauDegree_last {N : ℕ} {lam : QPartition (N + 1)} (a : Tableau lam) :
    tableauDegree a (Fin.last (N + 1)) = partitionSize lam - partitionSize (penultimate a) := by
  simp only [tableauDegree, entry_last, partitionSize]
  rfl

private theorem tableauWeight_split {N : ℕ} {lam : QPartition (N + 1)}
    (q : QParameter) (t : TParameter) (a : Tableau lam) :
    tableauWeight q t a = tableauWeight q t (lowerTableau a) *
      macdonaldPsi q t (penultimate a).1 lam.1 (interlaces_penultimate a) := by
  unfold tableauWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    simp only [macdonaldPsi, lowerTableau, entry_lowerArray]
    rfl
  · change macdonaldPsi q t (penultimate a).1 (entry a.1 (Fin.last (N + 1))) _ = _
    simp only [macdonaldPsi, entry_last]

/-- The one-variable branching rule obtained from Borodin–Corwin `7.13'`
and `7.14'` by separating the last row of the tableau. -/
theorem eval_macdonaldPPoly_branching (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition (N + 1)) (z : Fin (N + 2) → ℂ) :
    MvPolynomial.eval z (macdonaldPPoly (N + 1) q t lam) =
      ∑ d ∈ Finset.range (partitionSize lam + 1),
        let rows := (partitionsOfSize N d).filter (fun mu => Interlaces mu.1 lam.1)
        ∑ mu ∈ rows.attach,
          MvPolynomial.eval (fun j => z j.castSucc) (macdonaldPPoly N q t mu.1) *
            z (Fin.last (N + 1)) ^ (partitionSize lam - partitionSize mu.1) *
            macdonaldPsi q t mu.1.1 lam.1 (Finset.mem_filter.mp mu.2).2 := by
  rw [eval_macdonaldPPoly_tableaux]
  -- Group tableaux by the size and shape of the penultimate partition.
  let e : Tableau lam ≃ SplitTableau lam :=
    ⟨splitTableau, joinTableau, join_splitTableau, split_joinTableau⟩
  let term : SplitTableau lam → ℂ := fun s =>
    tableauWeight q t s.2.2 * tableauMonomial (fun j => z j.castSucc) s.2.2 *
      z (Fin.last (N + 1)) ^ (partitionSize lam - partitionSize s.2.1.1) *
      macdonaldPsi q t s.2.1.1.1 lam.1 (Finset.mem_filter.mp s.2.1.2).2
  calc
    _ = ∑ s, term s := by
      apply Fintype.sum_equiv e
      intro a
      -- The last strip contributes one exponent and one Pieri factor.
      change tableauWeight q t a * tableauMonomial z a = term (splitTableau a)
      rw [tableauWeight_split]
      unfold tableauMonomial
      rw [Fin.prod_univ_castSucc]
      simp only [term, splitTableau, ← tableauDegree_lower, tableauDegree_last, tableauMonomial]
      ring
    _ = _ := by
      -- Summing the lower tableaux gives the Macdonald polynomial of rank N + 1.
      simp only [Fintype.sum_sigma]
      simp only [Finset.univ_eq_attach]
      conv_rhs => rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro mu _
      rw [eval_macdonaldPPoly_tableaux, Finset.univ_eq_attach, Finset.sum_mul, Finset.sum_mul]

end

end PathLaws.Macdonald
