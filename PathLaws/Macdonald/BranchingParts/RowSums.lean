module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.StripRecurrence
import all PathLaws.Macdonald.BranchingParts.StripNormalization
import all PathLaws.Macdonald.BranchingParts.ColumnPoles
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.RestrictionAux

/-! Regrouping Borodin–Corwin `7.13'` and `piereEqn` over a common finite box. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

-- Extend the evaluation and the horizontal strip weight by zero on invalid shapes.
private def tableauValue (q : QParameter) (t : TParameter) (mu : Fin (n + 1) → ℕ)
    (x : Fin (n + 1) → ℂ) : ℂ :=
  if h : Antitone mu then eval x (macdonaldPPoly n q t ⟨mu, h⟩) else 0

private def horizontal (q : QParameter) (t : TParameter) (mu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) : ℂ :=
  if h : Interlaces mu lam then macdonaldPsi q t mu lam h else 0

-- At a nonzero last coordinate the quotient also makes sense after a vertical shift.
private def lastPower (z : ℂ) (lam : Fin (n + 1) → ℕ) (mu : Fin n → ℕ) : ℂ :=
  z ^ (∑ i, lam i) / z ^ (∑ i, mu i)

-- The product in Borodin–Corwin piereFormPrime, with zero for invalid increments.
private def vertical (q : QParameter) (t : TParameter) (mu : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) : ℂ :=
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let nu := incrementParts mu S
  if Antitone nu then
    ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      let d := nu i - nu j
      let b := j.val - i.val
      if i < j ∧ i ∉ S ∧ j ∈ S then
        ((1 - Q ^ (mu i - mu j) * T ^ (b - 1)) * (1 - Q ^ d * T ^ (b + 1))) /
          ((1 - Q ^ (mu i - mu j) * T ^ b) * (1 - Q ^ d * T ^ b))
      else 1
  else 0

-- For an actual vertical strip the printed product equals the spectral kernel.
private lemma vertical_eq (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) (hm : Antitone (incrementParts mu S)) :
    vertical q t mu S =
      ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
        verticalTerm (upperVerticalKernel (q.1 : ℂ) (t.1 : ℂ)
          (spectral (q.1 : ℂ) (t.1 : ℂ) mu)) S i j := by
  simp only [vertical, ite_eq_left hm]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold verticalTerm
  split
  · next h => exact (column_vertical_eq q t ht mu S hm i j h.1 h.2.1 h.2.2).symm
  · rfl

private def elementary (u : ℂ) (x : Fin n → ℂ) : ℂ := ∏ i, (1 + u * x i)

private lemma lower_antitone {mu : Fin (n + 1) → ℕ} {lam : Fin (n + 2) → ℕ}
    (h : Interlaces mu lam) : Antitone mu :=
  Fin.antitone_iff_succ_le.mpr fun i => (h i.succ).1.trans (h i.castSucc).2

private lemma tableauValue_snoc (q : QParameter) (t : TParameter) (lam : Fin (n + 2) → ℕ)
    (x : Fin (n + 1) → ℂ) (z : ℂ) (hz : z ≠ 0) (b : Fin (n + 1) → ℕ)
    (hb : ∀ i, lam i.castSucc ≤ b i) :
    tableauValue q t lam (Fin.snoc x z) =
      ∑ mu ∈ Iic b, horizontal q t mu lam * lastPower z lam mu * tableauValue q t mu x := by
  by_cases hl : Antitone lam
  case neg =>
    -- A non-partition cannot have any interlacing row.
    have he (mu : Fin (n + 1) → ℕ) : ¬ Interlaces mu lam :=
      fun h => hl (interlaced_upper_antitone _ _ h)
    simp [tableauValue, horizontal, hl, he]
  let L : QPartition (n + 1) := ⟨lam, hl⟩
  let rows := (Iic b).filter fun mu => Interlaces mu lam
  let size := fun mu : Fin (n + 1) → ℕ => ∑ i, mu i
  let F := fun mu => horizontal q t mu lam * lastPower z lam mu * tableauValue q t mu x
  have hs (mu) (hm : Interlaces mu lam) : size mu ≤ partitionSize L :=
    partitionSize_le_of_interlaces (mu := ⟨mu, lower_antitone hm⟩) (lam := L) hm
  have hi : ∀ mu ∈ rows, size mu ∈ range (partitionSize L + 1) :=
    fun mu hm => mem_range.mpr (Nat.lt_succ_of_le (hs mu (mem_filter.mp hm).2))
  -- Group the box by row size, then forget the attached partition proofs.
  have hbox : ∑ mu ∈ Iic b, F mu = ∑ mu ∈ rows, F mu := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro mu hm hn
    have he : ¬ Interlaces mu lam := fun h => hn (mem_filter.mpr ⟨hm, h⟩)
    simp [F, horizontal, he]
  change tableauValue q t lam _ = ∑ mu ∈ Iic b, F mu
  rw [hbox, ← sum_fiberwise_of_maps_to hi F, tableauValue, dite_eq_left hl,
    eval_macdonaldPPoly_branching]
  apply sum_congr rfl
  intro d _
  refine sum_nbij (fun m => m.val.val) ?_ ?_ ?_ ?_
  · intro m _
    obtain ⟨hm, he⟩ := mem_filter.mp m.property
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Iic.mpr fun i => (he i).1.trans (hb i), he⟩,
      mem_partitionsOfSize.mp hm⟩
  · exact fun _ _ _ _ e => Subtype.ext (Subtype.ext e)
  · intro mu hm
    obtain ⟨hr, hd⟩ := mem_filter.mp hm
    have he := (mem_filter.mp hr).2
    let m : QPartition n := ⟨mu, lower_antitone he⟩
    exact ⟨⟨m, mem_filter.mpr ⟨mem_partitionsOfSize.mpr hd, he⟩⟩, mem_attach _ _, rfl⟩
  · intro m _
    have he := (mem_filter.mp m.property).2
    have hp : z ^ (partitionSize L - partitionSize m.val) =
        lastPower z lam m.val.val := by
      unfold lastPower
      rw [pow_sub₀ z hz (show partitionSize m.val ≤ partitionSize L from hs _ he), div_eq_mul_inv]
      rfl
    simp only [Fin.snoc_castSucc, Fin.snoc_last, F, horizontal, dite_eq_left he, tableauValue,
      dite_eq_left m.val.property]
    change eval x (macdonaldPPoly n q t m.val) * z ^ (partitionSize L - partitionSize m.val) * _ = _
    rw [hp]
    ac_rfl

private lemma sum_increment (mu : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) :
    (∑ i, incrementParts mu S i) = (∑ i, mu i) + S.card := by
  simp [incrementParts, sum_add_distrib]

-- Convert the kernel to the coordinates before the increment.
private lemma row_increment (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu : Fin (n + 1) → ℕ)
    (lam : Fin (n + 2) → ℕ) (S : Finset (Fin (n + 1)))
    (hm : Antitone (incrementParts mu S)) :
    rowCoefficient q t (incrementParts mu S) lam S = horizontal q t mu lam * vertical q t mu S := by
  have hd : decrementParts (incrementParts mu S) S = mu := by
    funext i
    simp [decrementParts, incrementParts]
  have hp : ∀ i ∈ S, 0 < incrementParts mu S i := fun i hi => by simp [incrementParts, hi]
  by_cases h : Interlaces mu lam
  · rw [rowCoefficient, dite_eq_left ⟨hd.symm ▸ h, hp⟩, horizontal, dite_eq_left h]
    rw [vertical_eq q t ht mu S hm]
    unfold rowStripWeight
    congr 1
    · simp only [hd]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    unfold verticalTerm
    split
    · next hij =>
      simp only [verticalKernel, spectral_increment, hij.2.1, hij.2.2, ite_true, ite_false]
      rfl
    · rfl
  · rw [rowCoefficient, dite_eq_right (fun hh => h (hd ▸ hh.1)), horizontal, dite_eq_right h, zero_mul]

private def topBox (lam : Fin (n + 1) → ℕ) (i : Fin n) := lam i.castSucc + 1

-- For each mark set translate the lower box, then pad by zeros to a common box.
private lemma row_translate (q : QParameter) (t : TParameter) (ht : 0 < t.1) (lam : Fin (n + 2) → ℕ)
    (S : Finset (Fin (n + 1))) (f : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → ℂ)
    (hf : ∀ mu nu, ¬ Antitone nu → f mu nu = 0) :
    (∑ mu ∈ Iic (fun i : Fin (n + 1) => lam i.castSucc),
      horizontal q t mu lam * vertical q t mu S * f mu (incrementParts mu S)) =
      ∑ nu ∈ Iic (topBox lam), rowCoefficient q t nu lam S * f (decrementParts nu S) nu := by
  let b := fun i : Fin (n + 1) => lam i.castSucc
  let g := fun mu nu => rowCoefficient q t nu lam S * f mu nu
  trans ∑ mu ∈ Iic b, g mu (incrementParts mu S)
  · apply sum_congr rfl
    intro mu _
    by_cases hm : Antitone (incrementParts mu S)
    · unfold g
      rw [row_increment q t ht mu lam S hm]
    · simp [g, hf _ _ hm]
  refine (sum_increment_box S b g).trans ?_
  apply sum_subset
  · intro nu hn
    have h := mem_Iic.mp (mem_filter.mp hn).1
    apply mem_Iic.mpr
    intro i
    apply (h i).trans
    change b i + (if i ∈ S then 1 else 0) ≤ b i + 1
    split <;> omega
  intro nu _ hn
  have he : ¬ (Interlaces (decrementParts nu S) lam ∧ ∀ i ∈ S, 0 < nu i) := by
    intro h
    apply hn
    exact mem_filter.mpr ⟨mem_Iic.mpr fun i => Nat.sub_le_iff_le_add.mp (h.1 i).1, h.2⟩
  simp [g, rowCoefficient, he]

end

end PathLaws.Macdonald
