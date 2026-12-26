module

public import PathLaws.Macdonald.DifferenceTriangular
import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Commutation and polynomial dependence derived from the shift formula
in Borodin–Corwin `difopSEC`, preceding the eigenrelation `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald.EigenbasisAux

open scoped BigOperators

noncomputable section

section Interpolation

open Finset Polynomial

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private lemma prod_erase_eq_prod_ite {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → F) (a : α) :
    (∏ x ∈ univ.erase a, g x) = ∏ x, if x = a then 1 else g x := by
  rw [← Finset.filter_ne' (univ : Finset α) a, Finset.prod_filter]
  simp only [ne_eq, ite_not]

private lemma prod_erase_pair (f : Bool × ι → F) (b : Bool) (i : ι) :
    (∏ p ∈ (univ : Finset (Bool × ι)).erase (b, i), f p) =
      (∏ j ∈ (univ : Finset ι).erase i, f (b, j)) * ∏ j, f (!b, j) := by
  rw [prod_erase_eq_prod_ite, Fintype.prod_prod_type, Fintype.prod_bool, prod_erase_eq_prod_ite]
  cases b <;> simp [mul_comm]

private lemma weighted_values_sum_zero (v : Bool × ι → F) (hv : Function.Injective v)
    (hv₀ : ∀ p, v p ≠ 0) (P : F[X])
    (hdeg : P.degree < (univ : Finset (Bool × ι)).card) (hzero : P.eval 0 = 0) :
    ∑ p : Bool × ι, P.eval (v p) /
      (v p * ∏ a ∈ (univ : Finset (Bool × ι)).erase p, (v p - v a)) = 0 := by
  let s : Finset (Bool × ι) := univ
  have hn (p : Bool × ι) (_ : p ∈ s) : 0 ≠ v p := (hv₀ p).symm
  have hz := Lagrange.eval_interpolate_not_at_node (fun p => P.eval (v p)) hn
  rw [← Lagrange.eq_interpolate hv.injOn hdeg, hzero] at hz
  have hsum := (mul_eq_zero.mp hz.symm).resolve_left (Lagrange.eval_nodal_not_at_node hn)
  have hterm (p : Bool × ι) :
      Lagrange.nodalWeight s v p * (0 - v p)⁻¹ * P.eval (v p) =
        -(P.eval (v p) / (v p * ∏ a ∈ s.erase p, (v p - v a))) := by
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
    simp only [zero_sub, inv_neg, mul_neg, neg_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hterm, sum_neg_distrib, neg_eq_zero] at hsum
  exact hsum

def pairWeight (t u v : F) : F := (t * u - v) / (u - v)
private def numeratorFactor (q t u : F) : F[X] :=
  (C t * X - C u) * (X - C (t * u / q))

private lemma numeratorFactor_eval (q t u z : F) :
    (numeratorFactor q t u).eval z = (t * z - u) * (z - t * u / q) := by
  simp [numeratorFactor]

private lemma pair_eval_ne (q t u z : F) (hq : q ≠ 0) :
    (numeratorFactor q t u).eval z / ((z - u) * (z - u / q)) =
      pairWeight t z u * pairWeight t u (q * z) := by
  rw [numeratorFactor_eval, pairWeight, pairWeight, mul_div_mul_comm]
  have hscale (a : F) : z - a / q = -(a - q * z) / q := by
    field_simp
    ring
  rw [hscale (t * u), hscale u]
  rw [div_div_div_cancel_right₀ hq, neg_div_neg_eq]

omit [DecidableEq ι] in
private lemma numerator_degree (q t : F) (x : ι → F) (z : Bool × ι → F) :
    ((∏ j, numeratorFactor q t (x j)) -
        C (t ^ Fintype.card ι) * Lagrange.nodal univ z).degree <
      (univ : Finset (Bool × ι)).card := by
  classical
  let f := fun j => numeratorFactor q t (x j)
  have hlinear (j : ι) : (C t * X - C (x j)).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp))
  have hdeg (j : ι) : (f j).natDegree ≤ 2 := by
    apply (natDegree_mul_le ..).trans
    have h₂ : (X - C (t * x j / q)).natDegree ≤ 1 := by simp
    exact add_le_add (hlinear j) h₂
  have hcoeff (j : ι) : (f j).coeff 2 = t := by
    change ((C t * X - C (x j)) * (X - C (t * x j / q))).coeff (1 + 1) = t
    rw [coeff_mul_add_eq_of_natDegree_le (hlinear j) (by simp)]
    simp [coeff_sub]
  have hcard : (univ : Finset (Bool × ι)).card = Fintype.card ι * 2 := by
    simp [Fintype.card_prod, Nat.mul_comm]
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul, sub_eq_zero]
  obtain he | hlt := eq_or_lt_of_le hm
  · subst m
    change (∏ j, f j).coeff _ = _
    have hnodal : (Lagrange.nodal univ z).coeff (univ : Finset (Bool × ι)).card = 1 := by
      rw [← Lagrange.natDegree_nodal (s := univ) (v := z)]
      exact Lagrange.nodal_monic
    rw [hnodal, mul_one, hcard, ← card_univ (α := ι),
      coeff_prod_of_natDegree_le univ f 2 (fun i _ => hdeg i)]
    simp only [hcoeff, prod_const]
  · have htop : (∏ j, f j).natDegree ≤ (univ : Finset (Bool × ι)).card :=
      (natDegree_prod_le ..).trans (by
        rw [hcard]
        exact (sum_le_sum fun j _ => hdeg j).trans_eq (by simp))
    have hnodal := Lagrange.natDegree_nodal (s := univ) (v := z)
    change (∏ j, f j).coeff m = _
    rw [coeff_eq_zero_of_natDegree_lt (htop.trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (hnodal.trans_lt hlt), mul_zero]

private lemma weight_at_node (q t : F) (x : ι → F) (z : Bool × ι → F)
    (hz : z = fun p => if p.1 then x p.2 / q else x p.2)
    (hq : q ≠ 0) (hv : Function.Injective z) (hv₀ : ∀ p, z p ≠ 0)
    (b : Bool) (i : ι) :
    (∏ j, numeratorFactor q t (x j)).eval (z (b, i)) /
        (z (b, i) * ∏ a ∈ univ.erase (b, i), (z (b, i) - z a)) =
      (if b then -((t - 1) * (t - q) / (1 - q)) else (t - 1) * (t - q) / (1 - q)) *
        ∏ j ∈ univ.erase i,
          pairWeight t (z (b, i)) (x j) * pairWeight t (x j) (q * z (b, i)) := by
  rw [eval_prod, prod_erase_pair,
    ← mul_prod_erase univ (fun j => (numeratorFactor q t (x j)).eval (z (b, i))) (mem_univ i),
    ← mul_prod_erase univ (fun j => z (b, i) - z (!b, j)) (mem_univ i)]
  rw [show z (b, i) * ((∏ j ∈ univ.erase i, (z (b, i) - z (b, j))) *
        ((z (b, i) - z (!b, i)) * ∏ j ∈ univ.erase i, (z (b, i) - z (!b, j)))) =
      (z (b, i) * (z (b, i) - z (!b, i))) *
        ((∏ j ∈ univ.erase i, (z (b, i) - z (b, j))) *
          ∏ j ∈ univ.erase i, (z (b, i) - z (!b, j))) by ac_rfl,
    mul_div_mul_comm, ← prod_mul_distrib, ← prod_div_distrib]
  congr 1
  · have hx := hv₀ (false, i)
    have hcross : z (false, i) ≠ z (true, i) := hv.ne (by simp)
    have hq₁ : 1 - q ≠ 0 := by
      intro h
      have h' := sub_eq_zero.mp h
      apply hcross
      simp [hz, ← h']
    have hq₁' : -1 + q ≠ 0 := by
      rw [add_comm, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
      exact sub_ne_zero.mp hq₁
    rw [numeratorFactor_eval]
    cases b <;> simp only [hz, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    all_goals
      have hx' : x i ≠ 0 := by simpa [hz] using hx
      field_simp
      ring_nf
      all_goals field_simp [hq₁']
      all_goals ring
  · apply prod_congr rfl
    intro j _
    rw [← pair_eval_ne q t _ _ hq]
    congr 1
    cases b <;> simp [hz, mul_comm]

/-- The two sums of weights for disjoint shifts of sizes one and `r` agree.
The sums arise from composing the shifts in Borodin–Corwin `difopSEC`.
The proof interpolates the numerator at the two sets of poles. -/
private lemma singleton_shift_weight_sum (q t : F) (x : ι → F)
    (hq : q ≠ 0) (hq₁ : q ≠ 1) (hx : ∀ i, x i ≠ 0)
    (hsep : Function.Injective (fun p : Bool × ι => if p.1 then x p.2 / q else x p.2)) :
    (∑ i, ∏ j ∈ univ.erase i, pairWeight t (x i) (x j) *
          pairWeight t (x j) (q * x i)) =
      ∑ i, ∏ j ∈ univ.erase i, pairWeight t (x j) (x i) *
          pairWeight t (x i) (q * x j) := by
  classical
  by_cases ht₁ : t = 1
  · subst t
    have hdiff (i j : ι) (hij : i ≠ j) : x i - x j ≠ 0 :=
      sub_ne_zero.mpr (by simpa using hsep.ne (show (false, i) ≠ (false, j) by simp [hij]))
    have hshift (i j : ι) : x i - q * x j ≠ 0 := by
      intro h
      have hc := hsep.ne (show (true, i) ≠ (false, j) by simp)
      exact hc (by simpa using (div_eq_iff hq).mpr (by rw [mul_comm, sub_eq_zero.mp h]))
    simp only [pairWeight, one_mul]
    congr! 1 with i
    apply prod_congr rfl
    intro j hj
    have hne := ne_of_mem_erase hj
    simp [div_self (hdiff j i hne), div_self (hdiff i j hne.symm), div_self (hshift j i),
      div_self (hshift i j)]
  by_cases htq : t = q
  · subst t
    have hw (u v : F) (h₁ : u ≠ v) (h₂ : v ≠ q * u) :
        pairWeight q u v * pairWeight q v (q * u) = q := by
      unfold pairWeight
      field_simp
      ring
    have hd (i j : ι) (hij : i ≠ j) : x i ≠ x j := by
      simpa using hsep.ne (show (false, i) ≠ (false, j) by simp [hij])
    have hs (i j : ι) : x i ≠ q * x j := by
      intro h
      apply hsep.ne (show (true, i) ≠ (false, j) by simp)
      simpa using (div_eq_iff hq).mpr (by rw [h, mul_comm])
    congr! 1 with i
    apply prod_congr rfl
    intro j hj
    have hn := ne_of_mem_erase hj
    rw [hw _ _ (hd _ _ hn.symm) (hs _ _), hw _ _ (hd _ _ hn) (hs _ _)]
  let z := fun p : Bool × ι => if p.1 then x p.2 / q else x p.2
  have hz₀ (p : Bool × ι) : z p ≠ 0 := by
    dsimp [z]
    split_ifs
    · exact div_ne_zero (hx _) hq
    · exact hx _
  -- Subtract the leading multiple of the nodal polynomial before interpolation.
  let P := (∏ j, numeratorFactor q t (x j)) - C (t ^ Fintype.card ι) * Lagrange.nodal univ z
  have hP₀ : P.eval 0 = 0 := by
    simp only [P, eval_sub, eval_mul, eval_C, eval_prod, numeratorFactor_eval,
      Lagrange.eval_nodal, mul_zero, zero_sub, sub_eq_zero]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, ← prod_mul_distrib]
    simp only [z, Bool.false_eq_true, ite_true, ite_false]
    have hterm (i : ι) : -x i * -(t * x i / q) = t * (-(x i / q) * -x i) := by ring
    simp_rw [hterm, prod_mul_distrib, prod_const, card_univ]
  have hp := weighted_values_sum_zero z hsep hz₀ P (numerator_degree q t x z) hP₀
  have heval (p : Bool × ι) : P.eval (z p) =
      (∏ j, numeratorFactor q t (x j)).eval (z p) := by
    simp [P, Lagrange.eval_nodal_at_node (mem_univ p)]
  simp_rw [heval, Fintype.sum_prod_type, Fintype.sum_bool] at hp
  simp_rw [weight_at_node q t x z rfl hq hsep hz₀] at hp
  let c := (t - 1) * (t - q) / (1 - q)
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr ht₁) (sub_ne_zero.mpr htq)) (sub_ne_zero.mpr hq₁.symm)
  simp only [z, Bool.false_eq_true, ite_true, ite_false] at hp
  have hscale (u v : F) : pairWeight t (u / q) v = pairWeight t u (q * v) := by
    unfold pairWeight
    have h (a b : F) : a / q - b = (a - q * b) / q := by field_simp
    rw [← mul_div_assoc, h, h, div_div_div_cancel_right₀ hq]
  simp_rw [hscale, mul_div_cancel₀ _ hq, mul_comm (pairWeight t (_ : F) (q * _))] at hp
  rw [← mul_sum, ← mul_sum] at hp
  exact (mul_left_cancel₀ hc (eq_of_sub_eq_zero (by
    change c * _ - c * _ = 0
    simpa only [c, neg_mul, sub_eq_add_neg, add_comm] using hp)))

def scale (q : F) (I : Finset ι) (x : ι → F) (i : ι) : F :=
  if i ∈ I then q * x i else x i

def subsetWeight (t : F) (I : Finset ι) (x : ι → F) : F :=
  ∏ i, ∏ j, if i ∈ I ∧ j ∉ I then pairWeight t (x i) (x j) else 1

private lemma pairWeight_scale (q t u v : F) (hq : q ≠ 0) :
    pairWeight t (q * u) (q * v) = pairWeight t u v := by
  unfold pairWeight
  rw [mul_left_comm t q u, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hq]

omit [Fintype ι] in
private lemma scale_comm (q : F) (I J : Finset ι) (x : ι → F) :
    scale q I (scale q J x) = scale q J (scale q I x) := by
  funext i
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [scale, hi, hj]

omit [Fintype ι] in
private lemma scale_insert (q : F) (I : Finset ι) (x : ι → F) (i : ι) (hi : i ∉ I) :
    scale q I (scale q {i} x) = scale q (insert i I) x := by
  funext j
  by_cases hij : j = i
  · subst j; simp [scale, hi]
  · simp [scale, hij]

private lemma subsetWeight_overlap (q t : F) (hq : q ≠ 0) (J : Finset ι) (x : ι → F)
    (i : ι) (hi : i ∈ J) :
    subsetWeight t {i} x * subsetWeight t J (scale q {i} x) =
      subsetWeight t J x * subsetWeight t {i} (scale q J x) := by
  unfold subsetWeight
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J <;>
    simp_all [scale, pairWeight_scale, mul_comm]

private lemma prod_row (i : ι) (J : Finset ι) (g : ι → ι → F) :
    (∏ a, ∏ b, if a = i ∧ b ∈ J then g a b else 1) = ∏ b ∈ J, g i b := by
  calc
    _ = ∏ a, if a = i then ∏ b ∈ J, g a b else 1 := by
      apply prod_congr rfl
      intro a _
      by_cases ha : a = i <;> simp [ha]
    _ = _ := Fintype.prod_ite_eq' _ _

private lemma prod_column (i : ι) (J : Finset ι) (g : ι → ι → F) :
    (∏ a, ∏ b, if b = i ∧ a ∈ J then g a b else 1) = ∏ a ∈ J, g a i := by
  rw [prod_comm]
  exact prod_row i J (fun b a => g a b)

private lemma subsetWeight_disjoint_left (q t : F) (J : Finset ι) (x : ι → F)
    (i : ι) (hi : i ∉ J) :
    subsetWeight t {i} x * subsetWeight t J (scale q {i} x) =
      subsetWeight t (insert i J) x *
        ∏ j ∈ J, pairWeight t (x i) (x j) * pairWeight t (x j) (q * x i) := by
  rw [prod_mul_distrib,
    ← prod_row i J (fun a b => pairWeight t (x a) (x b)),
    ← prod_column i J (fun a b => pairWeight t (x a) (q * x b))]
  unfold subsetWeight
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J <;>
    simp_all [scale, mul_comm]

private lemma subsetWeight_disjoint_right (q t : F) (J : Finset ι) (x : ι → F)
    (i : ι) (hi : i ∉ J) :
    subsetWeight t J x * subsetWeight t {i} (scale q J x) =
      subsetWeight t (insert i J) x *
        ∏ j ∈ J, pairWeight t (x j) (x i) * pairWeight t (x i) (q * x j) := by
  rw [prod_mul_distrib,
    ← prod_column i J (fun a b => pairWeight t (x a) (x b)),
    ← prod_row i J (fun a b => pairWeight t (x a) (q * x b))]
  unfold subsetWeight
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    by_cases haJ : a ∈ J <;> by_cases hbJ : b ∈ J <;>
    simp_all [scale, mul_comm]

private lemma sum_disjoint_insert (r : ℕ) (g : Finset ι → ι → F) :
    (∑ J ∈ (univ : Finset ι).powersetCard r, ∑ i ∈ univ.filter (· ∉ J), g J i) =
      ∑ K ∈ (univ : Finset ι).powersetCard (r + 1), ∑ i ∈ K, g (K.erase i) i := by
  rw [← sum_sigma (f := fun (p : Σ _ : Finset ι, ι) => g p.1 p.2),
    ← sum_sigma (f := fun (p : Σ _ : Finset ι, ι) => g (p.1.erase p.2) p.2)]
  refine sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨J, i⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self _ _⟩
  · rintro ⟨J, i⟩ hp ⟨L, j⟩ hp' he
    have hij : i = j := congrArg Sigma.snd he
    subst j
    have hJ := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hL := (mem_filter.mp (mem_sigma.mp hp').2).2
    have hJL := congrArg (fun p : Σ _ : Finset ι, ι => p.1.erase i) he
    simpa [erase_insert hJ, erase_insert hL] using hJL
  · rintro ⟨K, i⟩ hp
    obtain ⟨hK, hi⟩ := mem_sigma.mp hp
    refine ⟨⟨K.erase i, i⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ]
      exact ⟨Nat.add_right_cancel ((card_erase_add_one hi).trans (mem_powersetCard.mp hK).2),
        notMem_erase _ _⟩
    · simp [insert_erase hi]
  · rintro ⟨J, i⟩ hp
    rw [erase_insert (mem_filter.mp (mem_sigma.mp hp).2).2]

def differenceAction (q t : F) (r : ℕ) (f : (ι → F) → F) (x : ι → F) : F :=
  ∑ I ∈ (univ : Finset ι).powersetCard r, subsetWeight t I x * f (scale q I x)

private lemma differenceAction_one (q t : F) (f : (ι → F) → F) (x : ι → F) :
    differenceAction q t 1 f x = ∑ i, subsetWeight t {i} x * f (scale q {i} x) := by
  unfold differenceAction
  rw [powersetCard_one, sum_map]
  rfl

private lemma differenceAction_commute_one (q t : F) (r : ℕ) (f : (ι → F) → F)
    (x : ι → F) (hq : q ≠ 0) (hq₁ : q ≠ 1) (hx : ∀ i, x i ≠ 0)
    (hsep : Function.Injective (fun p : Bool × ι => if p.1 then x p.2 / q else x p.2)) :
    differenceAction q t 1 (differenceAction q t r f) x =
      differenceAction q t r (differenceAction q t 1 f) x := by
  -- Expand both compositions and separate repeated shifts from disjoint shifts.
  rw [differenceAction_one, differenceAction]
  simp_rw [show ∀ y, differenceAction q t r f y = ∑ J ∈ (univ : Finset ι).powersetCard r,
    subsetWeight t J y * f (scale q J y) from fun _ => rfl, differenceAction_one, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, scale_comm q _ (_ : Finset ι) x]
  let L (J : Finset ι) (i : ι) := subsetWeight t {i} x *
    subsetWeight t J (scale q {i} x) * f (scale q J (scale q {i} x))
  let R (J : Finset ι) (i : ι) := subsetWeight t J x *
    subsetWeight t {i} (scale q J x) * f (scale q J (scale q {i} x))
  change (∑ J ∈ (univ : Finset ι).powersetCard r, ∑ i, L J i) =
    ∑ J ∈ (univ : Finset ι).powersetCard r, ∑ i, R J i
  have hsplit (G : Finset ι → ι → F) (J : Finset ι) :
      ∑ i, G J i = (∑ i ∈ J, G J i) + ∑ i ∈ univ.filter (· ∉ J), G J i := by
    simpa using (sum_filter_add_sum_filter_not univ (· ∈ J) (G J)).symm
  simp_rw [hsplit, sum_add_distrib, sum_disjoint_insert]
  congr 1
  · exact sum_congr rfl fun J _ => sum_congr rfl fun i hi => by
      simp only [L, R, subsetWeight_overlap q t hq J x i hi]
  · refine sum_congr rfl fun K _ => ?_
    let a := subsetWeight t K x
    let g := f (scale q K x)
    have hL (i : ι) (hi : i ∈ K) : L (K.erase i) i =
        a * (∏ j ∈ K.erase i, pairWeight t (x i) (x j) * pairWeight t (x j) (q * x i)) * g := by
      dsimp only [L]
      rw [subsetWeight_disjoint_left _ _ _ _ _ (notMem_erase _ _),
        scale_insert _ _ _ _ (notMem_erase _ _), insert_erase hi]
    have hR (i : ι) (hi : i ∈ K) : R (K.erase i) i =
        a * (∏ j ∈ K.erase i, pairWeight t (x j) (x i) * pairWeight t (x i) (q * x j)) * g := by
      dsimp only [R]
      rw [subsetWeight_disjoint_right _ _ _ _ _ (notMem_erase _ _),
        scale_insert _ _ _ _ (notMem_erase _ _), insert_erase hi]
    rw [sum_congr rfl hL, sum_congr rfl hR, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
    have hinj : Function.Injective (fun p : Bool × K => (p.1, (p.2 : ι))) := by
      intro p p' hp
      exact Prod.ext (congrArg (Prod.fst : Bool × ι → Bool) hp)
        (Subtype.ext (congrArg (Prod.snd : Bool × ι → ι) hp))
    have hh := singleton_shift_weight_sum q t (fun j : K => x j) hq hq₁
      (fun i => hx i) (hsep.comp hinj)
    -- Convert sums and the erased products on the subtype back to the selected coordinates.
    have hprod (i : K) (v : ι → F) : (∏ j ∈ (univ : Finset K).erase i, v j) =
        ∏ j ∈ K.erase i.val, v j := by
      let e : K ↪ ι := Function.Embedding.subtype _
      calc
        _ = ∏ j ∈ ((univ : Finset K).erase i).map e, v j := (prod_map ..).symm
        _ = _ := by
          rw [univ_eq_attach, map_erase, attach_map_val]
          rfl
    apply congrArg (fun y => a * y * g)
    rw [← Finset.sum_finset_coe _ K, ← Finset.sum_finset_coe _ K]
    calc
      _ = ∑ i : K, ∏ j ∈ univ.erase i,
          pairWeight t (x i) (x j) * pairWeight t (x j) (q * x i) :=
        sum_congr rfl fun i _ =>
          (hprod i (fun j => pairWeight t (x i) (x j) * pairWeight t (x j) (q * x i))).symm
      _ = _ := hh
      _ = _ := sum_congr rfl fun i _ =>
        hprod i (fun j => pairWeight t (x j) (x i) * pairWeight t (x i) (q * x j))


end Interpolation

section PolynomialAction

open KPZErgodicity.GridTail MvPolynomial DifferenceTriangular Finset

variable {N : ℕ}
local notation "V" => Fin (N + 1)
local notation "P" => MvPolynomial V ℂ
local notation "K" => FractionRing P

private lemma eval_factor {E : Type*} [Field E] [Algebra ℂ E] (x : V → E) (t : TParameter) (I : Finset V) (i j : V) :
    aeval x (factor (t.1 : ℂ) I i j) =
      (if i ∈ I ∧ j ∉ I then algebraMap ℂ E (t.1 : ℂ) else 1) * x i - x j := by
  by_cases h : i ∈ I ∧ j ∉ I <;> simp [factor, h]

/-- Evaluation of the cleared difference quotient, from Borodin–Corwin `difopSEC`. -/
theorem eval_quotient {E : Type*} [Field E] [Algebra ℂ E] (q : QParameter) (t : TParameter) (r : ℕ)
    {f g : P} (heq : macdonaldDifferenceNumerator N q t r f =
      macdonaldDifferenceDenominator N * g) (x : V → E) (hx : Function.Injective x) :
    aeval x g = differenceAction (algebraMap ℂ E (q.1 : ℂ)) (algebraMap ℂ E (t.1 : ℂ)) r
      (fun y => aeval y f) x := by
  classical
  let D : E := ∏ i, ∏ j ∈ univ.erase i, (x i - x j)
  have hD : D ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm)
  have h := congrArg (aeval x : P → E) heq
  rw [numerator_eq, map_sum, map_mul] at h
  have hd : aeval x (macdonaldDifferenceDenominator N) = D := by
    simp [macdonaldDifferenceDenominator, D]
  rw [hd, mul_comm D] at h
  rw [(eq_div_iff hD).2 h.symm, Finset.sum_div, differenceAction]
  apply sum_congr rfl
  intro I _
  rw [map_mul, map_prod, mul_div_right_comm]
  have hshift : aeval x (shift (q.1 : ℂ) I f) =
      aeval (scale (algebraMap ℂ E (q.1 : ℂ)) I x) f := by
    rw [shift, aeval_bind₁]
    apply congrArg (fun y => aeval y f)
    funext i
    by_cases hi : i ∈ I <;> simp [scale, hi]
  rw [hshift]
  congr 1
  unfold D subsetWeight
  simp only [map_prod, eval_factor, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  -- The absent diagonal factor is one in the subset weight.
  rw [← prod_erase univ (a := i) (by simp)]
  apply prod_congr rfl
  intro j hj
  by_cases hij : i ∈ I ∧ j ∉ I
  · simp [hij, pairWeight]
  · simp [hij, div_self (sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm))]

private lemma independent_coordinates {a b : ℂ} (ha : a ≠ 0) {i j : V} (hij : i ≠ j) :
    C a * X i ≠ (C b * X j : P) := by
  intro h
  have hc := congrArg (fun p : P => p.coeff (Finsupp.single i 1)) h
  exact ha (by simpa [coeff_C_mul, coeff_X, hij.symm, Finsupp.single_eq_single_iff] using hc)

private def coordinate (i : V) : K := algebraMap P K (X i)

private lemma coordinate_scaled_ne {i j : V} (hij : i ≠ j) {a b : ℂ} (ha : a ≠ 0) :
    algebraMap ℂ K a * coordinate i ≠ algebraMap ℂ K b * coordinate j := by
  simp only [IsScalarTower.algebraMap_apply ℂ P K]
  change algebraMap P K (C a) * algebraMap P K (X i) ≠
    algebraMap P K (C b) * algebraMap P K (X j)
  rw [← map_mul, ← map_mul]
  exact (IsFractionRing.injective P K).ne (independent_coordinates ha hij)

private lemma coordinate_inj : Function.Injective (coordinate (N := N)) :=
  (IsFractionRing.injective P K).comp X_injective

private lemma coordinate_shift_inj (q : QParameter) (I : Finset V) :
    Function.Injective (scale (algebraMap ℂ K (q.1 : ℂ)) I coordinate) := by
  intro i j h
  by_contra hij
  have hq₀ : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · exact @coordinate_scaled_ne _ i j hij (q.1 : ℂ) (q.1 : ℂ) hq₀
      (by simpa only [scale, hi, hj, ite_true] using h)
  · exact @coordinate_scaled_ne _ i j hij (q.1 : ℂ) 1 hq₀ (by simpa [scale, hi, hj] using h)
  · exact @coordinate_scaled_ne _ i j hij 1 (q.1 : ℂ) one_ne_zero (by simpa [scale, hi, hj] using h)
  · exact hij (coordinate_inj (by simpa [scale, hi, hj] using h))

private lemma coordinate_aeval :
    (aeval (coordinate (N := N)) : P →ₐ[ℂ] K) = IsScalarTower.toAlgHom ℂ P K := by
  ext i
  simp [coordinate]

/-- For the shift formula in Borodin–Corwin `difopSEC`, the normalized first
operator commutes with each normalized difference operator when the cleared
quotients exist. The proof matches repeated shifts and interpolates the
disjoint-shift weights in the coordinate fraction field. -/
theorem cleared_difference_commute_one (q : QParameter) (t : TParameter) (r : ℕ)
    {f f₁ fᵣ g h : P}
    (hf₁ : macdonaldDifferenceNumerator N q t 1 f = macdonaldDifferenceDenominator N * f₁)
    (hfᵣ : macdonaldDifferenceNumerator N q t r f = macdonaldDifferenceDenominator N * fᵣ)
    (hg : macdonaldDifferenceNumerator N q t 1 fᵣ = macdonaldDifferenceDenominator N * g)
    (hh : macdonaldDifferenceNumerator N q t r f₁ = macdonaldDifferenceDenominator N * h) :
    g = h := by
  classical
  let Q := algebraMap ℂ K (q.1 : ℂ)
  let T := algebraMap ℂ K (t.1 : ℂ)
  let x : V → K := coordinate
  have hq₀ : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
  have hq₁ : (q.1 : ℂ) ≠ 1 := by exact_mod_cast q.2.2.ne
  have hQ : Q ≠ 0 := by simpa only [Q, map_zero] using (algebraMap ℂ K).injective.ne hq₀
  have hQ₁ : Q ≠ 1 := by simpa only [Q, map_one] using (algebraMap ℂ K).injective.ne hq₁
  have hinj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hx₀ (i : V) : x i ≠ 0 := fun h =>
    MvPolynomial.X_ne_zero i (hinj (by simpa only [x, coordinate, map_zero] using h))
  have hx : Function.Injective x := coordinate_inj
  have hsep : Function.Injective (fun p : Bool × V => if p.1 then x p.2 / Q else x p.2) := by
    rintro ⟨b, i⟩ ⟨b', j⟩ he
    cases b <;> cases b' <;> simp at he
    · exact Prod.ext rfl (hx he)
    · have ht := (eq_div_iff hQ).mp he
      by_cases hij : i = j
      · subst j
        exact False.elim (hQ₁ (mul_left_cancel₀ (hx₀ i) (ht.trans (mul_one _).symm)))
      · exact False.elim (@coordinate_scaled_ne _ i j hij (q.1 : ℂ) 1 hq₀
          (by simpa [Q, mul_comm] using ht))
    · have ht := (div_eq_iff hQ).mp he
      by_cases hij : j = i
      · subst j
        exact False.elim (hQ₁ (mul_left_cancel₀ (hx₀ i) (ht.symm.trans (mul_one _).symm)))
      · exact False.elim (@coordinate_scaled_ne _ j i hij (q.1 : ℂ) 1 hq₀
          (by simpa [Q, mul_comm] using ht.symm))
    · exact Prod.ext rfl (hx ((div_left_inj' hQ).mp he))
  apply hinj
  change (IsScalarTower.toAlgHom ℂ P K) g = (IsScalarTower.toAlgHom ℂ P K) h
  rw [← coordinate_aeval, eval_quotient q t 1 hg x hx, eval_quotient q t r hh x hx]
  change differenceAction Q T 1 (fun y => aeval y fᵣ) x =
    differenceAction Q T r (fun y => aeval y f₁) x
  unfold differenceAction
  simp_rw [x, Q, eval_quotient q t r hfᵣ _ (coordinate_shift_inj q _),
    eval_quotient q t 1 hf₁ _ (coordinate_shift_inj q _)]
  exact differenceAction_commute_one Q T r (fun y => aeval y f) x hQ hQ₁ hx₀ hsep

private def differencePolynomial (q : K) (r : ℕ)
    (f : (V → K) → Polynomial K) (x : V → K) : Polynomial K :=
  ∑ I ∈ (univ : Finset V).powersetCard r,
    (∏ i, ∏ j, if i ∈ I ∧ j ∉ I then
      (Polynomial.X * Polynomial.C (x i) - Polynomial.C (x j)) *
        Polynomial.C ((x i - x j)⁻¹) else 1) *
    f (scale q I x)

private lemma differencePolynomial_eval (q t : K) (r : ℕ)
    (f : (V → K) → Polynomial K) (x : V → K) :
    (differencePolynomial q r f x).eval t =
      differenceAction q t r (fun y => (f y).eval t) x := by
  unfold differencePolynomial differenceAction subsetWeight
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod]
  refine sum_congr rfl fun I _ => congrArg (· * (f (scale q I x)).eval t) ?_
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, pairWeight, div_eq_mul_inv]

/-- The composition of two normalized shifts from Borodin–Corwin `difopSEC`
is polynomial in `t` in the coordinate fraction field. This extends pairwise
commutation through first-eigenvalue collisions. The disjoint-shift
interpolation is established separately by `singleton_shift_weight_sum`. -/
theorem difference_comp_polynomial (q : QParameter) (r s : ℕ) (f : P) :
    ∃ H : Polynomial K, ∀ (t : TParameter) {p g : P},
      macdonaldDifferenceNumerator N q t s f = macdonaldDifferenceDenominator N * p →
      macdonaldDifferenceNumerator N q t r p = macdonaldDifferenceDenominator N * g →
      H.eval (algebraMap ℂ K (t.1 : ℂ)) = algebraMap P K g := by
  let Q := algebraMap ℂ K (q.1 : ℂ)
  refine ⟨differencePolynomial Q r
    (differencePolynomial Q s (fun y => Polynomial.C (aeval y f))) coordinate, ?_⟩
  intro t p g hp hg
  simp_rw [differencePolynomial_eval, Polynomial.eval_C]
  rw [← show (aeval coordinate : P →ₐ[ℂ] K) g = algebraMap P K g from
    DFunLike.congr_fun coordinate_aeval g, eval_quotient q t r hg _ coordinate_inj]
  unfold differenceAction
  simp_rw [eval_quotient q t s hp _ (coordinate_shift_inj q _), differenceAction, Q]
end PolynomialAction
end
end PathLaws.Macdonald.EigenbasisAux
