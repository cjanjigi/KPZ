module

public import PathLaws.Macdonald.DifferenceTriangularAux
public import PathLaws.Macdonald.Givental
import all PathLaws.Macdonald.MonomialBasis -- reuses the orbit proofs below
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Borodin–Corwin give the coordinate shifts and subset weights preceding
`prop5`, which cites Macdonald VI (4.15) for the eigenrelation. Starting from the
shift formula, this Lean derivation cancels the common denominator, bounds the
quotient in each coordinate prefix, and computes the normalized diagonal. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail MvPolynomial DifferenceTriangular
open OpenMathHelpers (nzParts filter_fullParts sum_nzParts
  exists_equiv_comp_of_nzParts_eq coeff_eq_of_nzParts_eq coeff_msymm)
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

local notation "V" => Fin (n + 1)
local notation "E" => (Fin (n + 1) →₀ ℕ)
local notation "P" => MvPolynomial (Fin (n + 1)) ℂ

private def exp (lam : QPartition n) : E := Finsupp.equivFunOnFinite.symm lam.1

private abbrev m (lam : QPartition n) : P := msymm V ℂ (toNatPartition lam)

private lemma nzParts_exp (lam : QPartition n) :
    nzParts (exp lam) = (toNatPartition lam).parts :=
  (filter_fullParts (exp lam)).symm

private lemma coeff_m (lam : QPartition n) (a : E) :
    (m lam).coeff a = if nzParts a = nzParts (exp lam) then 1 else 0 := by
  rw [nzParts_exp, coeff_msymm]

private lemma nzParts_comp (a : E) (e : Equiv.Perm V) :
    nzParts (Finsupp.equivFunOnFinite.symm ((a : V → ℕ) ∘ e)) = nzParts a := by
  rw [← filter_fullParts, ← filter_fullParts a]
  apply congrArg (Multiset.filter (· ≠ 0))
  change Finset.univ.val.map ((a : V → ℕ) ∘ e) = Finset.univ.val.map a
  rw [← Multiset.map_map]
  have hu : (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by simp
  exact congrArg (fun s : Finset V => s.val.map a) hu

private lemma sorted_parts_unique {a b : E} (ha : Antitone (a : V → ℕ))
    (hb : Antitone (b : V → ℕ)) (h : nzParts a = nzParts b) : a = b := by
  obtain ⟨e, he⟩ := exists_equiv_comp_of_nzParts_eq h.symm
  have hab : (a : V → ℕ) = b ∘ e := funext he
  rw [hab] at ha
  apply Finsupp.ext
  exact congrFun (hab.trans (Tuple.unique_antitone (τ := Equiv.refl _) ha hb))

private def weight (w : V → ℕ) : E →+ ℕ where
  toFun a := ∑ i, w i * a i
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

private lemma weight_bound {w : V → ℕ} (hw : Antitone w) (lam : QPartition n)
    {a : E} (ha : a ∈ (m lam).support) : weight w a ≤ weight w (exp lam) := by
  -- Rearrangement bounds the weight of every permutation of the parts.
  have hparts : nzParts a = nzParts (exp lam) := by
    by_contra h
    exact (mem_support_iff.mp ha) (by simp [coeff_m, h])
  obtain ⟨e, he⟩ := exists_equiv_comp_of_nzParts_eq hparts.symm
  have hperm : (a : V → ℕ) = lam.1 ∘ e := funext he
  exact (show ∑ i, w i * a i ≤ ∑ i, w i * lam.1 i by
    rw [hperm]
    exact (hw.monovary lam.2).sum_mul_comp_perm_le_sum_mul)

private lemma weight_eq_of_strict {w : V → ℕ} (hw : StrictAnti w) (lam : QPartition n)
    {a : E} (ha : a ∈ (m lam).support) (heq : weight w a = weight w (exp lam)) :
    a = exp lam := by
  have hparts : nzParts a = nzParts (exp lam) := by
    by_contra h
    exact (mem_support_iff.mp ha) (by simp [coeff_m, h])
  obtain ⟨e, he⟩ := exists_equiv_comp_of_nzParts_eq hparts.symm
  have hperm : (a : V → ℕ) = lam.1 ∘ e := funext he
  -- With strict weights, equality forces the exponent tuple itself to be sorted.
  have hv : Monovary w (a : V → ℕ) := by
    change ∑ i, w i * a i = ∑ i, w i * lam.1 i at heq
    rw [hperm] at heq ⊢
    exact (hw.antitone.monovary lam.2).sum_mul_comp_perm_eq_sum_mul_iff.mp heq
  exact sorted_parts_unique
    (fun j k hjk => (lt_or_eq_of_le hjk).elim (fun h => hv.symm (hw h))
      (fun h => by subst k; exact le_rfl)) lam.2 hparts

private lemma shift_monomial (q : ℂ) (I : Finset V) (a : E) (c : ℂ) :
    shift q I (monomial a c) = monomial a (q ^ (∑ i ∈ I, a i) * c) := by
  rw [shift, bind₁_monomial]
  simp only [mul_pow, Finset.prod_mul_distrib, prod_X_pow_eq_monomial]
  have hq : (∏ i ∈ a.support, (if i ∈ I then C q else 1 : P) ^ a i) =
      C (q ^ (∑ i ∈ I, a i)) := by
    simp_rw [← C_1 (R := ℂ) (σ := V), ← apply_ite C, ← map_pow, ← map_prod]
    congr 1
    calc
      (∏ i ∈ a.support, (if i ∈ I then q else 1) ^ a i) =
        ∏ i ∈ a.support, if i ∈ I then q ^ a i else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          split_ifs <;> simp
      _ = q ^ (∑ i ∈ I, a i) := by
        rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]
        congr 1
        apply Finset.sum_subset (fun i hi => (Finset.mem_filter.mp hi).2)
        intro i hi hni
        have hnot : i ∉ a.support := fun h => hni (Finset.mem_filter.mpr ⟨h, hi⟩)
        exact Finsupp.notMem_support_iff.mp hnot
  rw [hq, ← mul_assoc, ← C_mul, mul_comm c, C_mul_monomial, mul_one]

private lemma coeff_shift (q : ℂ) (I : Finset V) (f : P) (a : E) :
    (shift q I f).coeff a = q ^ (∑ i ∈ I, a i) * f.coeff a := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, shift_monomial, coeff_sum, coeff_monomial]
  by_cases h : a ∈ f.support
  · rw [Finset.sum_eq_single_of_mem a h]
    · simp
    · intro b _ hb
      simp [hb]
  · rw [notMem_support_iff.mp h, mul_zero]
    exact Finset.sum_eq_zero fun b hb => by
      have hn : b ≠ a := fun e => h (e ▸ hb)
      simp [hn]

private lemma shifted_weight_bound {w : V → ℕ} (hw : Antitone w)
    (lam : QPartition n) (q : ℂ) (I : Finset V) :
    (weightLift (weight w) (shift q I (m lam))).natDegree ≤ weight w (exp lam) := by
  apply (natDegree_weightLift_le ..).mpr
  intro a ha
  apply weight_bound hw lam
  rw [mem_support_iff, coeff_shift] at ha
  exact mem_support_iff.mpr (right_ne_zero_of_mul ha)

private lemma strict_top_shift {w : V → ℕ} (hw : StrictAnti w)
    (lam : QPartition n) (q : ℂ) (I : Finset V) :
    (weightLift (weight w) (shift q I (m lam))).coeff (weight w (exp lam)) =
      monomial (exp lam) (q ^ (∑ i ∈ I, lam.1 i)) := by
  ext a
  rw [coeff_coeff_weightLift, coeff_monomial, coeff_shift, coeff_m]
  by_cases he : a = exp lam
  · subst a
    simp [exp]
  · rw [ite_eq_right (Ne.symm he)]
    split_ifs with hw' hp
    · have ha : a ∈ (m lam).support := mem_support_iff.mpr (by simp [coeff_m, hp])
      exact (he (weight_eq_of_strict hw lam ha hw')).elim
    · simp
    · rfl

private def pairDegree (w : V → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, max (w i) (w j)

private def factorProduct (t : ℂ) (I : Finset V) : P :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, factor t I i j

private lemma denominator_eq : macdonaldDifferenceDenominator n =
    factorProduct 1 (∅ : Finset V) := by
  simp [factorProduct, macdonaldDifferenceDenominator, factor]

private lemma lift_factor (w : V → ℕ) (t : ℂ) (I : Finset V) (i j : V) :
    weightLift (weight w) (factor t I i j) =
      Polynomial.monomial (w i) ((if i ∈ I ∧ j ∉ I then C t else 1) * X i) -
        Polynomial.monomial (w j) (X j) := by
  have h (k : V) : weight w (Finsupp.single k 1) = w k := by
    simp [weight, Finsupp.single_apply]
  have hl (c : ℂ) (k : V) :
      weightLift (weight w) (C c * X k) = Polynomial.monomial (w k) (C c * X k) := by
    rw [X, C_mul_monomial, mul_one, weightLift_monomial, h]
  unfold factor
  rw [map_sub]
  by_cases hij : i ∈ I ∧ j ∉ I
  · rw [ite_eq_left hij, hl]
    exact congrArg (_ - ·) (by simpa using hl 1 j)
  · simp only [ite_eq_right hij, one_mul]
    simpa using congrArg₂ (· - ·) (by simpa using hl 1 i) (by simpa using hl 1 j)

private lemma factor_bound (w : V → ℕ) (t : ℂ) (I : Finset V) (i j : V) :
    (weightLift (weight w) (factor t I i j)).natDegree ≤ max (w i) (w j) := by
  rw [lift_factor]
  exact Polynomial.natDegree_sub_le_of_le
    (Polynomial.natDegree_monomial_le _) (Polynomial.natDegree_monomial_le _)

private lemma factorProduct_bound (w : V → ℕ) (t : ℂ) (I : Finset V) :
    (weightLift (weight w) (factorProduct t I)).natDegree ≤ pairDegree w ∧
    (weightLift (weight w) (factorProduct t I)).coeff (pairDegree w) =
      ∏ i, ∏ j ∈ Finset.univ.erase i,
        (weightLift (weight w) (factor t I i j)).coeff (max (w i) (w j)) := by
  have hi (i : V) := polynomial_prod_bound (Finset.univ.erase i)
    (fun j => weightLift (weight w) (factor t I i j)) (fun j => max (w i) (w j))
    (fun j _ => factor_bound w t I i j)
  have h := polynomial_prod_bound Finset.univ
    (fun i : V => ∏ j ∈ Finset.univ.erase i, weightLift (weight w) (factor t I i j))
    (fun i => ∑ j ∈ Finset.univ.erase i, max (w i) (w j)) (fun i _ => (hi i).1)
  simp only [factorProduct, map_prod, pairDegree]
  exact ⟨h.1, h.2.trans (Finset.prod_congr rfl fun i _ => (hi i).2)⟩

private lemma denominator_degree (w : V → ℕ) :
    (weightLift (weight w) (macdonaldDifferenceDenominator n)).natDegree = pairDegree w := by
  rw [denominator_eq]
  have h := factorProduct_bound w 1 (∅ : Finset V)
  apply le_antisymm h.1
  apply Polynomial.le_natDegree_of_ne_zero
  rw [h.2]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [lift_factor, Polynomial.coeff_sub]
  simp only [Finset.notMem_empty, false_and, ite_false, one_mul, Polynomial.coeff_monomial]
  rcases lt_trichotomy (w i) (w j) with hlt | he | hgt
  · simp [max_eq_right hlt.le, hlt.ne, X_ne_zero]
  · simp [he, sub_ne_zero.mpr (X_injective.ne hij)]
  · simp [max_eq_left hgt.le, hgt.ne, X_ne_zero]

private lemma numerator_degree (w : V → ℕ) (hw : Antitone w)
    (q : QParameter) (t : TParameter) (r : ℕ) (hr : r ≤ n + 1) (lam : QPartition n) :
    (weightLift (weight w) (macdonaldDifferenceNumerator n q t r (m lam))).natDegree ≤
      pairDegree w + weight w (exp lam) := by
  rw [numerator_eq, map_sum]
  let s := (Finset.univ : Finset V).powersetCard r
  let p (I : Finset V) := weightLift (weight w)
    (factorProduct (t.1 : ℂ) I * shift (q.1 : ℂ) I (m lam))
  change (∑ I ∈ s, p I).natDegree ≤ _
  have hs : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hr)
  obtain ⟨I, _, hI⟩ := Finset.exists_max_image s (fun J => (p J).natDegree) hs
  refine (Polynomial.natDegree_sum_le_of_forall_le s p hI).trans ?_
  simp only [p, map_mul]
  exact Polynomial.natDegree_mul_le_of_le (factorProduct_bound w (t.1 : ℂ) I).1
    (shifted_weight_bound hw lam (q.1 : ℂ) I)

private lemma quotient_degree (w : V → ℕ) (hw : Antitone w)
    (q : QParameter) (t : TParameter) (r : ℕ) (hr : r ≤ n + 1) (lam : QPartition n) {g : P}
    (hg : macdonaldDifferenceNumerator n q t r (m lam) = macdonaldDifferenceDenominator n * g) :
    (weightLift (weight w) g).natDegree ≤ weight w (exp lam) := by
  by_cases h : weightLift (weight w) g = 0
  · simp [h]
  have hd := denominator_degree (n := n) w
  have hD : weightLift (weight w) (macdonaldDifferenceDenominator n) ≠ 0 := by
    intro hzero
    have hn := macdonaldDifferenceDenominator_ne_zero n
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hn
    have he := coeff_coeff_weightLift (weight w) (macdonaldDifferenceDenominator n)
      (weight w a) a
    simp [hzero] at he
    exact ha he.symm
  have hb := numerator_degree w hw q t r hr lam
  rw [hg, map_mul, Polynomial.natDegree_mul hD h, hd] at hb
  exact Nat.le_of_add_le_add_left hb

private lemma lift_total_product (t : ℂ) (I : Finset V) :
    weightLift (weight (fun _ : V => 1)) (factorProduct t I) =
      Polynomial.monomial (pairDegree (fun _ : V => 1)) (factorProduct t I) := by
  simp only [factorProduct, pairDegree, map_prod, lift_factor, max_self]
  simp only [← map_sub, prod_monomial, factor]

private lemma quotient_total_degree (q : QParameter) (t : TParameter) (r : ℕ)
    (lam : QPartition n) {g : P}
    (hg : macdonaldDifferenceNumerator n q t r (m lam) = macdonaldDifferenceDenominator n * g) :
    ∀ a ∈ g.support, ∑ i, a i = partitionSize lam := by
  let w : E →+ ℕ := weight (fun _ => 1)
  let b := pairDegree (fun _ : V => 1)
  have hshift (I : Finset V) : weightLift w (shift (q.1 : ℂ) I (m lam)) =
      Polynomial.monomial (partitionSize lam) (shift (q.1 : ℂ) I (m lam)) := by
    apply weightLift_eq_monomial
    intro a ha
    rw [mem_support_iff, coeff_shift, coeff_m] at ha
    have hp : nzParts a = nzParts (exp lam) := by
      by_contra hn
      simp [hn] at ha
    change ∑ i, 1 * a i = _
    simp only [one_mul]
    rw [← sum_nzParts a, hp, sum_nzParts]
    rfl
  have hnum : weightLift w (macdonaldDifferenceNumerator n q t r (m lam)) =
      Polynomial.monomial (b + partitionSize lam)
        (macdonaldDifferenceNumerator n q t r (m lam)) := by
    rw [numerator_eq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [map_mul]
    change weightLift w (factorProduct (t.1 : ℂ) I) * _ = _
    rw [lift_total_product, hshift, Polynomial.monomial_mul_monomial]
    rfl
  have hden : weightLift w (macdonaldDifferenceDenominator n) =
      Polynomial.monomial b (macdonaldDifferenceDenominator n) := by
    rw [denominator_eq, lift_total_product]
  have he : weightLift w g = Polynomial.monomial (partitionSize lam) g := by
    rw [hg, map_mul, hden, ← Polynomial.monomial_mul_monomial] at hnum
    exact mul_left_cancel₀
      (mt (Polynomial.monomial_eq_zero_iff _ _).mp (macdonaldDifferenceDenominator_ne_zero n)) hnum
  intro a ha
  have hc := coeff_coeff_weightLift w g (w a) a
  rw [he, Polynomial.coeff_monomial, ite_eq_left rfl] at hc
  by_contra h
  have hw : partitionSize lam ≠ w a := by
    change partitionSize lam ≠ ∑ i, 1 * a i
    simpa only [one_mul, ne_comm] using h
  simp only [ite_eq_right hw, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact mem_support_iff.mp ha hc.symm

private def staircase (i : V) : ℕ := n - i.val

private lemma staircase_strict : StrictAnti (staircase (n := n)) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have h : i.val < j.val := hij
  unfold staircase
  omega

private def cross (I : Finset V) (i j : V) : ℕ :=
  if i < j ∧ i ∈ I ∧ j ∉ I then 1 else 0

private lemma cross_sum (I : Finset V) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, cross I i j) =
      (∑ i ∈ I, staircase i) - I.card * (I.card - 1) / 2 := by
  have hinner (i : V) :
      (∑ j ∈ Finset.univ.erase i, cross I i j) =
        if i ∈ I then (Finset.Ioi i \ I).card else 0 := by
    by_cases hi : i ∈ I
    · simp only [hi, ite_true, cross, true_and, ← Finset.card_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, Finset.mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨h.1.ne', h⟩⟩
    · simp [cross, hi]
  simp only [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Remove the selected partners from each interval of later indices.
  have hcut (i : V) :
      (Finset.Ioi i \ I).card + (I.filter (i < ·)).card = staircase i := by
    have hcard : (Finset.Ioi i).card = staircase i := by simp [staircase]
    rw [← hcard]
    have he : I.filter (i < ·) = (Finset.Ioi i).filter (· ∈ I) := by ext j; simp [and_comm]
    rw [he]
    have he' : Finset.Ioi i \ I = (Finset.Ioi i).filter (· ∉ I) := by ext j; simp
    rw [he', add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have htotal := Finset.sum_congr (s₁ := I) rfl (fun i _ => hcut i)
  rw [Finset.sum_add_distrib] at htotal
  -- The removed partners count each unordered pair within the subset once.
  have hi : (∑ i ∈ I, (I.filter (i < ·)).card) = I.card * (I.card - 1) / 2 := by
    rw [← Nat.choose_two_right, ← Finset.card_product_filter_lt]
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hi] at htotal
  exact Nat.eq_sub_of_add_eq htotal

private lemma strict_top_factor (t : ℂ) (I : Finset V) {i j : V} (hij : j ≠ i) :
    let w := staircase (n := n)
    (weightLift (weight w) (factor t I i j)).coeff (max (w i) (w j)) =
      C (t ^ cross I i j) *
        (weightLift (weight w) (factor 1 ∅ i j)).coeff (max (w i) (w j)) := by
  dsimp only
  simp only [lift_factor, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Finset.notMem_empty, false_and, ite_false, one_mul]
  rcases lt_or_gt_of_ne hij with h | h
  · have hw := staircase_strict h
    simp [max_eq_right hw.le, hw.ne, cross, not_lt_of_ge h.le]
  · have hw := staircase_strict h
    simp only [max_eq_left hw.le, ite_eq_right hw.ne, sub_zero, cross, h,
      true_and]
    split_ifs <;> simp

private lemma strict_top_product (t : ℂ) (I : Finset V) :
    let w := staircase (n := n)
    (weightLift (weight w) (factorProduct t I)).coeff (pairDegree w) =
      C (t ^ ((∑ i ∈ I, staircase i) - I.card * (I.card - 1) / 2)) *
        (weightLift (weight w) (macdonaldDifferenceDenominator n)).coeff (pairDegree w) := by
  dsimp only
  rw [denominator_eq, (factorProduct_bound _ _ _).2, (factorProduct_bound _ _ _).2, ← cross_sum]
  have h (i : V) :
      (∏ j ∈ Finset.univ.erase i, (weightLift (weight staircase) (factor t I i j)).coeff
        (max (staircase i) (staircase j))) =
      C (t ^ (∑ j ∈ Finset.univ.erase i, cross I i j)) *
        ∏ j ∈ Finset.univ.erase i, (weightLift (weight staircase) (factor 1 ∅ i j)).coeff
          (max (staircase i) (staircase j)) := by
    rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => strict_top_factor t I (Finset.ne_of_mem_erase hj)
  simp_rw [h, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]

private lemma diagonal_coeff (q : QParameter) (t : TParameter) (r : ℕ)
    (hr : r ≤ n + 1) (lam : QPartition n) {g : P}
    (hg : macdonaldDifferenceNumerator n q t r (m lam) = macdonaldDifferenceDenominator n * g) :
    g.coeff (exp lam) = macdonaldDifferenceEigenvalue n q t r lam := by
  let w := staircase (n := n)
  let D := (weightLift (weight w) (macdonaldDifferenceDenominator n)).coeff (pairDegree w)
  let d := weight w (exp lam)
  have hD : D ≠ 0 := by
    change (weightLift (weight w) (macdonaldDifferenceDenominator n)).coeff (pairDegree w) ≠ 0
    have hb := denominator_degree (n := n) w
    rw [← hb, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    intro hz
    have hc := coeff_coeff_weightLift (weight w) (macdonaldDifferenceDenominator n)
    have hzero : macdonaldDifferenceDenominator n = 0 := by
      ext a
      simpa [hz] using (hc (weight w a) a).symm
    exact macdonaldDifferenceDenominator_ne_zero n hzero
  have hnum :
      (weightLift (weight w) (macdonaldDifferenceNumerator n q t r (m lam))).coeff
        (pairDegree w + d) =
      D * (macdonaldDifferenceEigenvalue n q t r lam • monomial (exp lam) 1) := by
    rw [numerator_eq, map_sum, Polynomial.finsetSum_coeff, macdonaldDifferenceEigenvalue,
      Finset.sum_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [map_mul]
    change ((weightLift (weight w) (factorProduct (t.1 : ℂ) I)) *
      (weightLift (weight w) (shift (q.1 : ℂ) I (m lam)))).coeff (pairDegree w + d) = _
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (factorProduct_bound w _ _).1
      (shifted_weight_bound staircase_strict.antitone lam _ _),
      strict_top_shift staircase_strict, strict_top_product, (Finset.mem_powersetCard.mp hI).2]
    simp only [smul_monomial, smul_eq_mul, mul_one, staircase]
    rw [mul_comm (C _) D, mul_assoc, C_mul_monomial, mul_comm ((t.1 : ℂ) ^ _)]
  rw [hg, map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
    (denominator_degree w).le (quotient_degree w staircase_strict.antitone q t r hr lam hg)] at hnum
  have hc := congrArg (fun p : P => p.coeff (exp lam)) (mul_left_cancel₀ hD hnum)
  simpa [d, coeff_coeff_weightLift, coeff_smul, coeff_monomial] using hc

private def prefixWeight (k i : V) : ℕ := if i ≤ k then 1 else 0

private lemma prefix_antitone (k : V) : Antitone (prefixWeight k) := by
  intro i j hij
  by_cases h : j ≤ k
  · simp [prefixWeight, h, hij.trans h]
  · simp [prefixWeight, h]

private lemma weight_prefix (k : V) (a : E) :
    weight (prefixWeight k) a = ∑ i ∈ Finset.univ.filter (· ≤ k), a i := by
  simp only [weight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prefixWeight, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

private lemma expansion (g : P) (hg : g.IsSymmetric) (lam : QPartition n)
    (htotal : ∀ a ∈ g.support, ∑ i, a i = partitionSize lam)
    (hprefix : ∀ a ∈ g.support, ∀ k : V, weight (prefixWeight k) a ≤ weight (prefixWeight k) (exp lam)) :
    g = g.coeff (exp lam) • m lam +
      ∑ mu ∈ (partitionsOfSize n (partitionSize lam)).filter (StrictDominance · lam),
        g.coeff (exp mu) • m mu := by
  ext a
  -- Sort the exponent to find its partition and use symmetry to transport the coefficient.
  let e := Tuple.sort (α := ℕᵒᵈ) a
  let mu : QPartition n := ⟨a ∘ e, Tuple.monotone_sort (α := ℕᵒᵈ) a⟩
  have hm : nzParts a = nzParts (exp mu) := (nzParts_comp a e).symm
  have hcoeff : g.coeff a = g.coeff (exp mu) := coeff_eq_of_nzParts_eq hg hm.symm
  have hiff (nu : QPartition n) : nzParts a = nzParts (exp nu) ↔ nu = mu := by
    constructor
    · intro h
      exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective
        (sorted_parts_unique nu.2 mu.2 (h.symm.trans hm)))
    · rintro rfl
      exact hm
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_smul, smul_eq_mul, coeff_m, hiff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  by_cases he : mu = lam
  · subst lam
    have hn : mu ∉ (partitionsOfSize n (partitionSize mu)).filter (StrictDominance · mu) := by
      exact fun h => (Finset.mem_filter.mp h).2.2.1 rfl
    simp [hcoeff, hn]
  · have hsize : partitionSize mu = ∑ i, a i :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hm' : mu ∈ (partitionsOfSize n (partitionSize lam)).filter (StrictDominance · lam) ↔
        StrictDominance mu lam := by
      simp only [Finset.mem_filter, mem_partitionsOfSize]
      exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
    by_cases ha : a ∈ g.support
    · have hd : StrictDominance mu lam := by
        refine ⟨hsize.trans (htotal a ha), he, ?_⟩
        intro k
        have hh := hprefix (exp mu) (mem_support_iff.mpr (hcoeff ▸ mem_support_iff.mp ha)) k
        rw [weight_prefix, weight_prefix] at hh
        exact hh
      simp [hcoeff, Ne.symm he, hm'.mpr hd]
    · have hzero := notMem_support_iff.mp ha
      simp [hzero, ← hcoeff, Ne.symm he]

/-- The operator given by Borodin–Corwin's shift formula preceding `prop5`
acts triangularly on monomial symmetric polynomials. The proof cancels the
common denominator, bounds the support by dominance, and computes the diagonal
with the scalar power of `t` removed. The eigenrelation cited in `prop5` is
Macdonald VI (4.15). -/
theorem macdonaldDifference_monomial_triangular (N : ℕ) (q : QParameter) (t : TParameter)
    (r : ℕ) (hr : r ≤ N + 1) (lam : QPartition N) :
    ∃ a : QPartition N → ℂ,
      macdonaldDifferenceNumerator N q t r (MvPolynomial.msymm (Fin (N + 1)) ℂ
          (toNatPartition lam)) =
        macdonaldDifferenceDenominator N *
          (macdonaldDifferenceEigenvalue N q t r lam •
              MvPolynomial.msymm (Fin (N + 1)) ℂ (toNatPartition lam) +
            ∑ mu ∈ (partitionsOfSize N (partitionSize lam)).filter (StrictDominance · lam),
              a mu • MvPolynomial.msymm (Fin (N + 1)) ℂ (toNatPartition mu)) := by
  -- The common denominator cancels on the symmetric input.
  obtain ⟨g, hsymm, hg⟩ := exists_symmetric_quotient q t r
    (msymm_isSymmetric (σ := Fin (N + 1)) (R := ℂ) (toNatPartition lam))
  -- Homogeneity and the degree in every prefix restrict the monomial support.
  have hd := quotient_total_degree q t r lam hg
  have hp (a : Fin (N + 1) →₀ ℕ) (ha : a ∈ g.support) (k : Fin (N + 1)) :
      weight (prefixWeight k) a ≤ weight (prefixWeight k) (exp lam) :=
    (natDegree_weightLift_le ..).mp
      (quotient_degree (prefixWeight k) (prefix_antitone k) q t r hr lam hg) a ha
  -- The strictly decreasing staircase weights give the diagonal entry.
  have hdiag := diagonal_coeff q t r hr lam hg
  have hexp := expansion g hsymm lam hd hp
  exact ⟨fun mu => g.coeff (exp mu), hg.trans (congrArg (_ * ·) (hdiag ▸ hexp))⟩

end
end PathLaws.Macdonald
