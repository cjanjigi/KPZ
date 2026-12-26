module

public import PathLaws.Macdonald.TorusRelativeNormsAux
import all PathLaws.Macdonald.TorusRelativeNormsAux
import all PathLaws.Macdonald.BranchingParts.RowSums
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate

/-! Relative Macdonald torus norms from the Pieri-adjoint recurrence, the
author-approved replacement for the citation to Macdonald VI §9, Exercise
1(d), followed by induction. At `zeroT`, every non-adjacent pair contributes
unit factors, leaving only the adjacent-pair denominator tails in the printed
specialization of Borodin–Corwin 3948–3951. -/

@[expose] public section

open KPZErgodicity.GridTail Finset MeasureTheory MvPolynomial
open scoped BigOperators Classical

noncomputable section

namespace PathLaws.Macdonald

variable {N : ℕ}

private def gapTerm (q : QParameter) (t : TParameter) (d k : ℕ) : ℂ :=
  (q.1 : ℂ) ^ d * (t.1 : ℂ) ^ k

private def gapNorm (q : QParameter) (t : TParameter) (d k : ℕ) : ℂ :=
  let A (d k : ℕ) := qPochhammerInf q (gapTerm q t d k)
  A d k * A (d + 1) k / (A d (k + 1) * A (d + 1) (k - 1))

private def gapPieri (q : QParameter) (t : TParameter) (d e k : ℕ) : ℂ :=
  let B (d k : ℕ) := 1 - gapTerm q t d k
  B d (k - 1) * B e (k + 1) / (B d k * B e k)

private lemma gapPieri_ne_zero (q : QParameter) (t : TParameter) (d e k : ℕ)
    (hd : 0 < d) (hk : 0 < k) : gapPieri q t d e k ≠ 0 :=
  div_ne_zero (mul_ne_zero (one_sub_gapTerm_ne q t _ _ (Or.inl hd))
    (one_sub_gapTerm_ne q t _ _ (Or.inr (Nat.succ_pos k))))
    (mul_ne_zero (one_sub_gapTerm_ne q t _ _ (Or.inr hk))
      (one_sub_gapTerm_ne q t _ _ (Or.inr hk)))

-- Split off one factor of each tail in the norm. Their quotient is precisely
-- the Pieri factor that multiplies the smaller-gap norm to give the larger one.
private lemma gapNorm_succ (q : QParameter) (t : TParameter) (d k : ℕ) (hk : 0 < k) :
    gapPieri q t (d + 1) d k * gapNorm q t d k = gapNorm q t (d + 1) k := by
  let A (d k : ℕ) := qPochhammerInf q (gapTerm q t d k)
  let B (d k : ℕ) := 1 - gapTerm q t d k
  have hstep (a b : ℕ) : A a b = B a b * A (a + 1) b := by
    have he := qPochhammer_mul_tail_arg q (gapTerm q t a b) 1
    simpa only [A, B, qPochhammer, prod_range_one, pow_zero, mul_one, one_mul, pow_one,
      gapTerm, pow_succ, mul_right_comm] using he.symm
  have hA (a b : ℕ) (h : 0 < a ∨ 0 < b) : A a b ≠ 0 :=
    qPochhammerInf_ne_zero q (norm_gapTerm_lt_one q t a b h)
  have hB (a b : ℕ) (h : 0 < a ∨ 0 < b) : B a b ≠ 0 :=
    one_sub_gapTerm_ne q t a b h
  change (B (d + 1) (k - 1) * B d (k + 1) / (B (d + 1) k * B d k)) *
    (A d k * A (d + 1) k / (A d (k + 1) * A (d + 1) (k - 1))) =
      A (d + 1) k * A (d + 1 + 1) k / (A (d + 1) (k + 1) * A (d + 1 + 1) (k - 1))
  rw [hstep d k, hstep (d + 1) k, hstep d (k + 1), hstep (d + 1) (k - 1)]
  field_simp [hA (d + 1) (k + 1) (Or.inl (Nat.succ_pos d)),
    hA (d + 1 + 1) (k - 1) (Or.inl (Nat.succ_pos (d + 1))),
    hB (d + 1) (k - 1) (Or.inl (Nat.succ_pos d)),
    hB d (k + 1) (Or.inr (Nat.succ_pos k)), hB (d + 1) k (Or.inr hk), hB d k (Or.inr hk)]

-- Put the two strip coefficients and the norm product on the same index set.
private lemma vertical_product (q : QParameter) (t : TParameter)
    (mu : Fin (N + 1) → ℕ) (S : Finset (Fin (N + 1)))
    (hs : Antitone (incrementParts mu S)) :
    vertical q t mu S = ∏ i, ∏ j ∈ univ.filter (i < ·),
      if i ∉ S ∧ j ∈ S then
        gapPieri q t (mu i - mu j) (incrementParts mu S i - incrementParts mu S j)
          (j.val - i.val)
      else 1 := by
  simp only [vertical, ite_eq_left hs, prod_filter]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases h : i < j
  · simp [h, h.le, gapPieri, gapTerm]
  · simp [h]

private lemma singleton_upper_gap (mu : QPartition N) (m : Fin (N + 1))
    (hs : Antitone (incrementParts mu.val {m})) (i : Fin (N + 1)) (hi : i < m) :
    mu.val i - mu.val m =
      (incrementParts mu.val {m} i - incrementParts mu.val {m} m) + 1 := by
  have h := hs hi.le
  simp only [incrementParts, mem_singleton, ite_eq_right hi.ne, ite_true, add_zero] at h ⊢
  omega

private lemma vertical_singleton_ne_zero (q : QParameter) (t : TParameter)
    (mu : QPartition N) (m : Fin (N + 1)) (hs : Antitone (incrementParts mu.val {m})) :
    vertical q t mu.val {m} ≠ 0 := by
  rw [vertical_product q t mu.val {m} hs]
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
  have hij := (mem_filter.mp hj).2
  split
  · next h =>
    have hm : j = m := mem_singleton.mp h.2
    subst j
    exact gapPieri_ne_zero q t _ _ _
      (by rw [singleton_upper_gap mu m hs i hij]; exact Nat.succ_pos _)
      (Nat.sub_pos_of_lt hij)
  · exact one_ne_zero

-- Only gaps ending or starting at the added row change. On the former
-- the forward strip supplies the factor. On the latter the complement does.
private lemma norm_product_pieri_step (q : QParameter) (t : TParameter)
    (mu : QPartition N) (m : Fin (N + 1)) (hs : Antitone (incrementParts mu.val {m})) :
    let lam := stripAdd mu {m} hs
    vertical q t mu.val {m} * macdonaldTorusNormSq N q t lam =
      vertical q t lam.val ({m}ᶜ) * macdonaldTorusNormSq N q t mu := by
  intro lam
  have hc : Antitone (incrementParts lam.val ({m}ᶜ)) := by
    change Antitone (incrementParts (incrementParts mu.val {m}) ({m}ᶜ))
    rw [incrementParts_compl]
    exact (fullShift mu).property
  rw [vertical_product q t mu.val {m} hs, vertical_product q t lam.val ({m}ᶜ) hc]
  change (_ * (∏ i, ∏ j ∈ univ.filter (i < ·),
    gapNorm q t (lam.val i - lam.val j) (j.val - i.val))) =
    _ * (∏ i, ∏ j ∈ univ.filter (i < ·),
      gapNorm q t (mu.val i - mu.val j) (j.val - i.val))
  simp only [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j hj
  have hij := (mem_filter.mp hj).2
  have hk : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
  by_cases hjm : j = m
  · subst j
    have he := singleton_upper_gap mu m hs i hij
    simp only [mem_singleton, hij.ne, not_false_eq_true, and_true, ite_true,
      mem_compl, not_true_eq_false, and_false, ite_false, one_mul]
    change gapPieri q t (mu.val i - mu.val m)
      (incrementParts mu.val {m} i - incrementParts mu.val {m} m) _ *
      gapNorm q t (incrementParts mu.val {m} i - incrementParts mu.val {m} m) _ = _
    rw [he]
    exact gapNorm_succ q t _ _ hk
  · rcases eq_or_ne i m with rfl | him
    · have hnew : lam.val i - lam.val j = mu.val i - mu.val j + 1 := by
        change incrementParts mu.val {i} i - incrementParts mu.val {i} j = _
        simp only [incrementParts, mem_singleton, hjm, ite_false, ite_true, add_zero]
        have h := mu.property hij.le
        omega
      have hshift : incrementParts lam.val ({i}ᶜ) = (fullShift mu).val :=
        incrementParts_compl mu {i}
      rw [hshift]
      simp only [mem_singleton, not_true_eq_false, false_and, ite_false, one_mul,
        mem_compl, not_false_eq_true, hjm, and_true, ite_true,
        fullShift, Nat.add_sub_add_right, hnew]
      exact (gapNorm_succ q t _ _ hk).symm
    · have hi' : lam.val i = mu.val i := by
        simp [lam, stripAdd, incrementParts, him]
      have hj' : lam.val j = mu.val j := by
        simp [lam, stripAdd, incrementParts, hjm]
      simp [mem_compl, him, hjm, hi', hj']

-- A last positive row can be decreased while preserving the partition.
private lemma exists_remove_box (lam : QPartition N) (hne : ∃ i, 0 < lam.val i) :
    ∃ (mu : QPartition N) (m : Fin (N + 1)),
      partitionSize mu < partitionSize lam ∧ incrementParts mu.val {m} = lam.val := by
  let rows := univ.filter fun i => 0 < lam.val i
  have hrows : rows.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let m := rows.max' hrows
  have hmem : m ∈ rows := max'_mem rows hrows
  have hm : 0 < lam.val m := (mem_filter.mp hmem).2
  have hright (j : Fin (N + 1)) (hj : m < j) : lam.val j = 0 := by
    by_contra h
    have hmj := le_max' rows j (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩)
    exact (not_le_of_gt hj) hmj
  let p : Fin (N + 1) → ℕ := fun i => lam.val i - if i = m then 1 else 0
  have hp (i j : Fin (N + 1)) (hij : i ≤ j) : p j ≤ p i := by
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · by_cases hi : i = m
      · subst i
        simp [p, hright j hij]
      · exact (Nat.sub_le _ _).trans (by simpa [p, hi] using lam.property hij.le)
  let mu : QPartition N := ⟨p, fun _ _ => hp _ _⟩
  refine ⟨mu, m, ?_, ?_⟩
  · change (∑ i, p i) < ∑ i, lam.val i
    refine sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨m, mem_univ _, ?_⟩
    simpa only [p, ite_true] using (Nat.sub_lt hm Nat.one_pos)
  · funext i
    change (p i + if i ∈ ({m} : Finset (Fin (N + 1))) then 1 else 0) = _
    by_cases hi : i = m
    · subst i
      simp [p, Nat.sub_add_cancel hm]
    · simp [p, hi]

/-- The ratio of the squared norm in Borodin–Corwin `9ex1d` to the empty
partition norm, written by cross multiplication. -/
theorem macdonald_torus_norm_relative (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    let F := torusPairIntegrand N q t
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t lam))
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t lam))
    let E := torusPairIntegrand N q t (fun _ => 1) (fun _ => 1)
    IntegrableOn F (qPlancherelTorus N) ∧ IntegrableOn E (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) *
          macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ =
        (∫ θ in qPlancherelTorus N, E θ) * macdonaldTorusNormSq N q t lam := by
  -- Induct on the size of the partition by removing one legal box.
  induction lam using (measure (fun p : QPartition N => partitionSize p)).wf.induction with
  | h lam ih =>
    intro F E
    have hP := (macdonaldPPoly N q t lam).continuous_eval
    refine ⟨integrableOn_torusPairIntegrand N q t hP hP,
      integrableOn_torusPairIntegrand N q t continuous_const continuous_const, ?_⟩
    by_cases hpos : ∃ i, 0 < lam.val i
    · obtain ⟨mu, m, hsize, hm⟩ := exists_remove_box lam hpos
      have hs : Antitone (incrementParts mu.val {m}) := hm.symm ▸ lam.property
      have hlam : stripAdd mu {m} hs = lam := Subtype.ext hm
      have hpair := (torus_norm_pieri_step q t mu {m} hs).2.2
      have hprod := norm_product_pieri_step q t mu m hs
      have hind := (ih mu hsize).2.2
      simp only [hlam] at hpair hprod
      -- The integral and the proposed product satisfy the same recurrence.
      -- The coefficient of the added box is nonzero.
      apply mul_left_cancel₀ (vertical_singleton_ne_zero q t mu m hs)
      rw [← mul_assoc, hpair, mul_assoc, hind, ← mul_assoc, mul_comm
        (vertical q t lam.val ({m}ᶜ)), mul_assoc, ← hprod]
      ring
    · have hzero : lam = ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
        apply Subtype.ext
        funext i
        exact Nat.eq_zero_of_not_pos (fun hi => hpos ⟨i, hi⟩)
      subst lam
      simp only [F, E, macdonaldPPoly_empty, map_one]

end PathLaws.Macdonald
