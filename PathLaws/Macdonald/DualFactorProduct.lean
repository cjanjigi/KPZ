module

public import PathLaws.Macdonald.DualFactorPieri
import all PathLaws.Macdonald.DualFactorPieri
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.BranchingAux
import Mathlib.Order.Interval.Finset.Fin

/-! Comparing the arm–leg product with one-box Pieri coefficients. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset
open scoped BigOperators Classical

noncomputable section

private def tailFactor (q : QParameter) (t : TParameter) (a l : ℕ) : ℂ :=
  tailRatio q t ((q.val : ℂ) ^ a * (t.val : ℂ) ^ l)

private lemma tailFactor_ne (q : QParameter) (t : TParameter) (a l : ℕ) :
    tailFactor q t a l ≠ 0 :=
  psi_factor_ne q t (psi_arg_bound q t a l)

private lemma tailFactor_ratio (q : QParameter) (t : TParameter) (a l : ℕ) :
    tailFactor q t a l / tailFactor q t (a + 1) l =
      (1 - (q.val : ℂ) ^ a * (t.val : ℂ) ^ (l + 1)) /
        (1 - (q.val : ℂ) ^ (a + 1) * (t.val : ℂ) ^ l) := by
  let u := (q.val : ℂ) ^ a * (t.val : ℂ) ^ l
  have hu : ‖u‖ ≤ 1 := psi_arg_bound q t a l
  have he : tailFactor q t (a + 1) l =
      tailFactor q t a l * shiftRatio (q.val : ℂ) (t.val : ℂ) u := by
    simpa only [tailFactor, u, pow_succ', mul_assoc] using tailRatio_mul_q q t hu
  rw [he, div_mul_eq_div_div, div_self (tailFactor_ne q t a l), one_div, shiftRatio, inv_div]
  unfold u
  rw [pow_succ' (t.val : ℂ), pow_succ' (q.val : ℂ)]
  congr 2 <;> ring

private lemma column_interval {N : ℕ} (lam : QPartition N) (j : Fin (N + 1))
    (c : ℕ) (h₁ : c < lam.val j)
    (h₂ : (Fin.snoc (α := fun _ => ℕ) lam.val 0) j.succ ≤ c) :
    (univ.filter (fun k : Fin (N + 1) => c < lam.val k)) = Iic j := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_Iic]
  constructor
  · intro hk
    by_contra hn
    have hj : j.val < k.val := lt_of_not_ge hn
    have hjs : j.succ ≤ k.castSucc := by simpa [Fin.le_def] using hj
    have hp := (padPartition N (N + 1) lam).property hjs
    rw [pad_succ_val, Fin.snoc_castSucc] at hp
    exact (not_lt_of_ge (hp.trans h₂)) hk
  · exact fun h => h₁.trans_le (lam.property h)

private lemma prod_cell_interval (f : ℕ → ℂ) (hf : ∀ n, f n ≠ 0) {a b m : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) :
    (∏ c ∈ Ico a b, f (m - (c + 1)) / f (m - c)) = f (m - b) / f (m - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp [hf]
  | succ b hab ih =>
    rw [prod_Ico_succ_top hab, ih (by omega)]
    field_simp [hf]

private lemma macdonaldB_as_tail_product (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    macdonaldB N q t lam =
      ∏ i : Fin (N + 1), ∏ j ∈ univ.filter (i ≤ ·),
        tailFactor q t (lam.val i - lam.val j) (j.val - i.val) /
          tailFactor q t (lam.val i - (Fin.snoc (α := fun _ => ℕ) lam.val 0) j.succ) (j.val - i.val) := by
  -- Group a row's cells by the bottom row of their column.
  unfold macdonaldB
  apply prod_congr rfl
  intro i _
  let height (c : ℕ) := (univ.filter (fun k : Fin (N + 1) => c < lam.val k)).card
  have hheight (c : ℕ) (k : Fin (N + 1)) : k.val < height c ↔ c < lam.val k :=
    Fin.lt_card_filter_univ_iff_apply_of_imp (fun k => c < lam.val k)
      (fun _ _ hv h => h.trans_le (lam.property hv))
  let bottom (c : ℕ) : Fin (N + 1) := ⟨height c - 1, by
    have hh : height c ≤ N + 1 := by
      simpa [height] using (card_filter_le (univ : Finset (Fin (N + 1))) (fun k => c < lam.val k))
    omega⟩
  have hmaps : ∀ c ∈ range (lam.val i), bottom c ∈ univ.filter (i ≤ ·) := by
    intro c hc
    have hh := (hheight c i).mpr (mem_range.mp hc)
    exact mem_filter.mpr ⟨mem_univ _, show i.val ≤ height c - 1 by omega⟩
  rw [← prod_fiberwise_of_maps_to hmaps]
  apply prod_congr rfl
  intro j hj
  have hij := (mem_filter.mp hj).2
  have hlo : (Fin.snoc (α := fun _ => ℕ) lam.val 0) j.succ ≤ lam.val j := by
    have h := (padPartition N (N + 1) lam).property (show j.castSucc ≤ j.succ by simp [Fin.le_def])
    simpa only [pad_succ_val, Fin.snoc_castSucc] using h
  have hset : (range (lam.val i)).filter (fun c => bottom c = j) =
      Ico ((Fin.snoc (α := fun _ => ℕ) lam.val 0) j.succ) (lam.val j) := by
    ext c
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hc, hb⟩
      have hh := (hheight c i).mpr hc
      have he : height c - 1 = j.val := congrArg Fin.val hb
      refine ⟨?_, (hheight c j).mp (by omega)⟩
      induction j using Fin.lastCases with
      | last => simp
      | cast k =>
        rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact Nat.le_of_not_gt (fun hg => by
          have hh' := (hheight c k.succ).mpr hg
          simp only [Fin.val_castSucc] at he
          simp only [Fin.val_succ] at hh'
          omega)
    · rintro ⟨hc, hd⟩
      have hi := column_interval lam j c hd hc
      have he : height c = j.val + 1 := by simp [height, hi, Fin.card_Iic]
      exact ⟨hd.trans_le (lam.property hij), Fin.ext (by dsimp [bottom]; omega)⟩
  rw [hset, ← prod_cell_interval (fun a => tailFactor q t a (j.val - i.val))
    (fun a => tailFactor_ne q t a _) hlo (lam.property hij)]
  apply prod_congr rfl
  intro c hc
  obtain ⟨hl, hu⟩ := mem_Ico.mp hc
  have hb := column_interval lam j c hu hl
  have hleg : (univ.filter (fun k : Fin (N + 1) => i < k ∧ c < lam.val k)).card =
      j.val - i.val := by
    rw [show (univ.filter (fun k : Fin (N + 1) => i < k ∧ c < lam.val k)) = Ioc i j by
      ext k
      have hk := Finset.ext_iff.mp hb k
      simp only [mem_filter, mem_univ, true_and, mem_Iic] at hk
      simp [hk]]
    exact Fin.card_Ioc i j
  rw [hleg, show lam.val i - c = lam.val i - (c + 1) + 1 by
    have := hu.trans_le (lam.property hij)
    omega, tailFactor_ratio]

private lemma one_sub_qt_ne (q : QParameter) (t : TParameter) (a l : ℕ)
    (h : a ≠ 0 ∨ l ≠ 0) : 1 - (q.val : ℂ) ^ a * (t.val : ℂ) ^ l ≠ 0 := by
  have hnorm : ‖(q.val : ℂ) ^ a * (t.val : ℂ) ^ l‖ < 1 := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos q.2.1, abs_of_nonneg t.2.1]
    rcases h with ha | hl
    · exact (mul_le_of_le_one_right (pow_nonneg q.2.1.le _)
        (pow_le_one₀ t.2.1 t.2.2.le)).trans_lt (pow_lt_one₀ q.2.1.le q.2.2 ha)
    · exact (mul_le_of_le_one_left (pow_nonneg t.2.1 _)
        (pow_le_one₀ q.2.1.le q.2.2.le)).trans_lt (pow_lt_one₀ t.2.1 t.2.2 hl)
  intro hz
  rw [← sub_eq_zero.mp hz, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

private lemma vertical_one_ne {N : ℕ} (q : QParameter) (t : TParameter)
    (mu : QPartition N) (m : Fin (N + 1)) (hm : m ∈ addableRows mu) :
    verticalPieriWeight q t mu.val {m} ≠ 0 := by
  have ha : Antitone (verticalPieriParts mu.val {m}) := (mem_filter.mp hm).2
  simp only [verticalPieriWeight, ite_eq_left ha]
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j _
  split
  · next h =>
    have hj : j = m := mem_singleton.mp h.2.2
    subst j
    have hi : i ≠ m := h.1.ne
    have hh := ha h.1.le
    simp only [verticalPieriParts, mem_singleton, hi, ite_false, add_zero, ite_true] at hh
    have hd : mu.val i - mu.val m ≠ 0 := by omega
    have hl : m.val - i.val ≠ 0 := by
      have : i.val < m.val := h.1
      omega
    exact div_ne_zero (mul_ne_zero (one_sub_qt_ne q t _ _ (Or.inl hd))
      (one_sub_qt_ne q t _ _ (Or.inr (Nat.succ_ne_zero _))))
      (mul_ne_zero (one_sub_qt_ne q t _ _ (Or.inr hl)) (one_sub_qt_ne q t _ _ (Or.inr hl)))
  · exact one_ne_zero

private lemma tailFactor_vertical (q : QParameter) (t : TParameter)
    (d l : ℕ) (hd : 0 < d) (hl : 0 < l) :
    (tailFactor q t (d - 1) l / tailFactor q t d l) *
        (tailFactor q t d (l - 1) / tailFactor q t (d - 1) (l - 1)) =
      ((1 - (q.val : ℂ) ^ d * (t.val : ℂ) ^ (l - 1)) *
        (1 - (q.val : ℂ) ^ (d - 1) * (t.val : ℂ) ^ (l + 1))) /
        ((1 - (q.val : ℂ) ^ d * (t.val : ℂ) ^ l) *
          (1 - (q.val : ℂ) ^ (d - 1) * (t.val : ℂ) ^ l)) := by
  have h₁ : d - 1 + 1 = d := by omega
  have h₂ : l - 1 + 1 = l := by omega
  rw [show tailFactor q t d (l - 1) / tailFactor q t (d - 1) (l - 1) =
      (tailFactor q t (d - 1) (l - 1) / tailFactor q t d (l - 1))⁻¹ by rw [inv_div]]
  conv_lhs =>
    rw [← h₁]
    rw [Nat.add_sub_cancel, tailFactor_ratio, tailFactor_ratio, h₁, h₂]
  rw [inv_div, div_mul_div_comm]
  ac_rfl

private lemma one_box_product_ratio {N : ℕ} (q : QParameter) (t : TParameter)
    (mu : QPartition N) (m : Fin (N + 1)) (hm : m ∈ addableRows mu) :
    macdonaldPsi q t mu.val (padPartition N (N + 1) (addBoxPartition mu m hm)).val
        (interlaces_addBox mu m hm) * macdonaldB N q t (addBoxPartition mu m hm) =
      ((1 - (t.val : ℂ)) / (1 - (q.val : ℂ))) *
        verticalPieriWeight q t mu.val {m} * macdonaldB N q t mu := by
  let lam := addBoxPartition mu m hm
  let A := mu.val
  let B := lam.val
  let A' := Fin.snoc (α := fun _ => ℕ) A 0
  let B' := Fin.snoc (α := fun _ => ℕ) B 0
  let F (i j : Fin (N + 1)) (u v : ℕ) := tailFactor q t (u - v) (j.val - i.val)
  let R (i j : Fin (N + 1)) := F i j (B i) (B j) / F i j (B i) (A j)
  let S (i j : Fin (N + 1)) := F i j (A i) (A' j.succ) / F i j (A i) (B' j.succ)
  let W (i : Fin (N + 1)) :=
    ∏ j ∈ univ.filter (i ≤ ·),
      if i < j ∧ i ∉ ({m} : Finset _) ∧ j ∈ ({m} : Finset _) then
        ((1 - (q.val : ℂ) ^ (A i - A j) * (t.val : ℂ) ^ (j.val - i.val - 1)) *
          (1 - (q.val : ℂ) ^ (B i - B j) * (t.val : ℂ) ^ (j.val - i.val + 1))) /
          ((1 - (q.val : ℂ) ^ (A i - A j) * (t.val : ℂ) ^ (j.val - i.val)) *
            (1 - (q.val : ℂ) ^ (B i - B j) * (t.val : ℂ) ^ (j.val - i.val)))
      else 1
  have hB (j) : B j = A j + if j = m then 1 else 0 := by
    simp [B, A, lam, addBoxPartition, addBox, verticalPieriParts]
  have hmB : B m = A m + 1 := by simp [hB]
  have hsame (j) (hj : j ≠ m) : B j = A j := by simp [hB, hj]
  have hnext (j : Fin (N + 1)) (hj : j.succ ≠ m.castSucc) : B' j.succ = A' j.succ := by
    have h : ∀ k : Fin (N + 2), k ≠ m.castSucc → B' k = A' k := by
      intro k
      induction k using Fin.lastCases with
      | last => simp [A', B']
      | cast k =>
        intro hk
        simpa only [A', B', Fin.snoc_castSucc] using hsame k (fun e => hk (congrArg Fin.castSucc e))
    exact h _ hj
  have hw : verticalPieriWeight q t mu.val {m} = ∏ i, W i := by
    have ha : Antitone (verticalPieriParts mu.val {m}) := lam.property
    simp only [verticalPieriWeight, ite_eq_left ha]
    rfl
  -- Cancel the common infinite products in each triangular factor.
  have hprod :
      macdonaldPsi q t mu.val (padPartition N (N + 1) lam).val (interlaces_addBox mu m hm) *
          macdonaldB N q t lam =
        ((∏ i, ∏ j ∈ univ.filter (i ≤ ·), R i j * S i j)) * macdonaldB N q t mu := by
    rw [macdonaldB_as_tail_product, macdonaldB_as_tail_product]
    unfold macdonaldPsi
    simp only [pad_succ_val, Fin.snoc_castSucc, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    change (F i j (A i) (A j) * F i j (B i) (B' j.succ) /
        (F i j (B i) (A j) * F i j (A i) (B' j.succ))) *
          (F i j (B i) (B j) / F i j (B i) (B' j.succ)) =
      R i j * S i j * (F i j (A i) (A j) / F i j (A i) (A' j.succ))
    have hn (u v) : F i j u v ≠ 0 := tailFactor_ne q t _ _
    unfold R S
    field_simp [hn]
  rw [hprod, hw]
  congr 1
  -- The first ratio changes in column m and the second changes in the column
  -- immediately preceding m.
  have hr (i : Fin (N + 1)) :
      (∏ j ∈ univ.filter (i ≤ ·), R i j) = if i ≤ m then R i m else 1 := by
    by_cases hi : i ≤ m
    · rw [ite_eq_left hi]
      refine prod_eq_single_of_mem m (by simp [hi]) (fun j _ hj => ?_)
      simp [R, hsame j hj, F, tailFactor_ne]
    · rw [ite_eq_right hi]
      exact prod_eq_one fun j hj => by
        have hn : j ≠ m := fun h => hi (h ▸ (mem_filter.mp hj).2)
        simp [R, hsame j hn, F, tailFactor_ne]
  have hs_ge (i : Fin (N + 1)) (hi : m ≤ i) :
      (∏ j ∈ univ.filter (i ≤ ·), S i j) = 1 := by
    apply prod_eq_one
    intro j hj
    have hn : j.succ ≠ m.castSucc := by
      have hle : m.val ≤ j.val := hi.trans (mem_filter.mp hj).2
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at he
      omega
    simp [S, hnext j hn, F, tailFactor_ne]
  have hW (i : Fin (N + 1)) (hi : ¬ i < m) : W i = 1 := by
    apply prod_eq_one
    intro j _
    by_cases hj : j = m
    · subst j
      simp [hi]
    · simp [hj]
  have hrow (i : Fin (N + 1)) :
      (∏ j ∈ univ.filter (i ≤ ·), R i j * S i j) =
        (if i = m then (1 - (t.val : ℂ)) / (1 - (q.val : ℂ)) else 1) * W i := by
    rw [prod_mul_distrib, hr]
    rcases lt_trichotomy i m with hi | rfl | hi
    · let p : Fin (N + 1) := ⟨m.val - 1, by omega⟩
      have hip : i ≤ p := show i.val ≤ m.val - 1 by
        have : i.val < m.val := hi
        omega
      have hep : p.succ = m.castSucc := Fin.ext (by
        have : i.val < m.val := hi
        simp only [Fin.val_succ, Fin.val_castSucc, p]
        omega)
      have hps : (∏ j ∈ univ.filter (i ≤ ·), S i j) = S i p := by
        refine prod_eq_single_of_mem p (by simp [hip]) (fun j _ hj => ?_)
        have hn : j.succ ≠ m.castSucc := fun he => hj (Fin.succ_inj.mp (he.trans hep.symm))
        simp [S, hnext j hn, F, tailFactor_ne]
      have hw' : W i =
          ((1 - (q.val : ℂ) ^ (A i - A m) * (t.val : ℂ) ^ (m.val - i.val - 1)) *
            (1 - (q.val : ℂ) ^ (B i - B m) * (t.val : ℂ) ^ (m.val - i.val + 1))) /
            ((1 - (q.val : ℂ) ^ (A i - A m) * (t.val : ℂ) ^ (m.val - i.val)) *
              (1 - (q.val : ℂ) ^ (B i - B m) * (t.val : ℂ) ^ (m.val - i.val))) := by
        unfold W
        rw [prod_eq_single_of_mem m (by simp [hi.le])]
        · simp [hi, hi.ne]
        · intro j _ hj
          simp [hj]
      have hA : A m + 1 ≤ A i := by
        have he := lam.property hi.le
        change B m ≤ B i at he
        rwa [hmB, hsame i hi.ne] at he
      have hd : 0 < A i - A m := by omega
      have hl : 0 < m.val - i.val := Nat.sub_pos_of_lt hi
      have hdiff : B i - B m = A i - A m - 1 := by rw [hsame _ hi.ne, hmB]; omega
      have hdist : p.val - i.val = m.val - i.val - 1 := by dsimp [p]; omega
      rw [ite_eq_left hi.le, hps, ite_eq_right hi.ne, one_mul, hw']
      unfold R S F
      rw [hsame _ hi.ne, hep]
      simp only [A', B', Fin.snoc_castSucc]
      rw [hdist, hmB, show A i - (A m + 1) = A i - A m - 1 by omega]
      exact tailFactor_vertical q t _ _ hd hl
    · rw [ite_eq_left le_rfl, hs_ge _ le_rfl, mul_one, ite_eq_left rfl, hW _ (lt_irrefl _), mul_one]
      unfold R F
      rw [Nat.sub_self, Nat.sub_self, hmB, Nat.add_sub_cancel_left, tailFactor_ratio]
      simp
    · rw [ite_eq_right (not_le_of_gt hi), hs_ge _ hi.le, ite_eq_right hi.ne',
        hW _ (not_lt_of_ge hi.le), one_mul]
  simp_rw [hrow]
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

end

end PathLaws.Macdonald
