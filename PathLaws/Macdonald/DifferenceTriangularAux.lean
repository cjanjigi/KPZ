module

public import PathLaws.Macdonald.Defs.Polynomials
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.RingTheory.SimpleRing.Principal

/-! Borodin–Corwin give the coordinate shifts and subset weights preceding
`prop5`, which cites Macdonald VI (4.15) for the eigenrelation. This module proves
cancellation directly from the shift formula and gives the weighted-degree
lemmas used to bound the support and compute the normalized diagonal. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail MvPolynomial
open scoped BigOperators Classical

noncomputable section

/-- The product of variable differences used as the common denominator for
the shift formula preceding Borodin–Corwin `prop5` is nonzero. -/
theorem macdonaldDifferenceDenominator_ne_zero (N : ℕ) :
    macdonaldDifferenceDenominator N ≠ 0 := by
  unfold macdonaldDifferenceDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact fun h => (Finset.ne_of_mem_erase hj) (X_injective (sub_eq_zero.mp h)).symm

namespace DifferenceTriangular

variable {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) ℂ

/-- The ordered-pair factor obtained by clearing the denominators in the
subset weights preceding Borodin–Corwin `prop5`. -/
def factor (t : ℂ) (I : Finset (Fin (n + 1))) (i j : Fin (n + 1)) : P :=
  (if i ∈ I ∧ j ∉ I then C t else 1) * X i - X j

/-- The simultaneous coordinate shift in the formula preceding
Borodin–Corwin `prop5`. -/
def shift (q : ℂ) (I : Finset (Fin (n + 1))) : P →ₐ[ℂ] P :=
  bind₁ fun i => (if i ∈ I then C q else 1) * X i

/-- The cleared numerator is the sum of shifts multiplied by the cleared
subset weights from the formula preceding Borodin–Corwin `prop5`. -/
theorem numerator_eq (q : QParameter) (t : TParameter) (r : ℕ) (f : P) :
    macdonaldDifferenceNumerator n q t r f =
      ∑ I ∈ Finset.univ.powersetCard r,
        (∏ i, ∏ j ∈ Finset.univ.erase i, factor (t.1 : ℂ) I i j) *
          shift (q.1 : ℂ) I f := by
  unfold macdonaldDifferenceNumerator
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    unfold factor
    split_ifs <;> simp
  · unfold shift
    congr 2
    funext i
    split_ifs <;> simp

private lemma prod_erase_equiv {M : Type*} [CommMonoid M]
    (e : Equiv.Perm (Fin (n + 1))) (F G : Fin (n + 1) → Fin (n + 1) → M)
    (h : ∀ i j, F i j = G (e i) (e j)) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, F i j) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, G i j := by
  apply Fintype.prod_equiv e
  intro i
  exact Finset.prod_equiv e (by simp) (fun j _ => h i j)

private lemma denominator_symmetric : (macdonaldDifferenceDenominator n).IsSymmetric := by
  intro e
  unfold macdonaldDifferenceDenominator
  simp only [map_prod, map_sub, rename_X]
  exact prod_erase_equiv e _ _ (fun _ _ => rfl)

private lemma numerator_symmetric (q : QParameter) (t : TParameter) (r : ℕ)
    {f : P} (hf : f.IsSymmetric) : (macdonaldDifferenceNumerator n q t r f).IsSymmetric := by
  intro e
  rw [numerator_eq, map_sum]
  let E : Equiv.Perm (Finset (Fin (n + 1))) :=
    ⟨Finset.map e.toEmbedding, Finset.map e.symm.toEmbedding,
      fun I => by ext i; simp, fun I => by ext i; simp⟩
  apply Finset.sum_equiv E
  · intro I
    simp [E, Finset.mem_powersetCard]
  · intro I _
    have hmem (i : Fin (n + 1)) : e i ∈ E I ↔ i ∈ I := by simp [E]
    rw [map_mul]
    congr 1
    · simp only [map_prod]
      apply prod_erase_equiv e
      intro i j
      simp only [factor, map_sub, map_mul, rename_X, hmem]
      split_ifs <;> simp
    · conv_rhs => rw [← hf e]
      unfold shift
      rw [rename_bind₁, bind₁_rename]
      congr 2
      funext i
      simp only [map_mul, rename_X]
      by_cases hi : i ∈ I
      · simp [hi, (hmem i).mpr hi]
      · have hei : e i ∉ E I := fun h => hi ((hmem i).mp h)
        simp [hi, hei]

private lemma dvd_iff_collapse {i j : Fin (n + 1)} {f : P} :
    X i - X j ∣ f ↔ rename (fun k => if k = i then j else k) f = 0 := by
  let d : P := X i - X j
  let ρ : P →ₐ[ℂ] P := rename (fun k => if k = i then j else k)
  have hd : ρ d = 0 := by
    by_cases h : j = i <;> simp [ρ, d, h]
  change d ∣ f ↔ ρ f = 0
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, hd, zero_mul]
  · intro hf
    let J : Ideal P := Ideal.span {d}
    let π : P →ₐ[ℂ] P ⧸ J := Ideal.Quotient.mkₐ ℂ J
    have hπ : π d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have he : π.comp ρ = π := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, ρ, rename_X]
      by_cases h : k = i
      · subst k
        simp only [d, map_sub, sub_eq_zero] at hπ
        simpa using hπ.symm
      · simp [h]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π f = 0
    rw [← he]
    simp [hf]

private lemma prime_difference {i j : Fin (n + 1)} (hij : i ≠ j) :
    Prime (X i - X j : P) := by
  let ρ : P →ₐ[ℂ] P := rename (fun k => if k = i then j else k)
  have hd : (X i - X j : P) ≠ 0 := fun h => hij (X_injective (sub_eq_zero.mp h))
  refine ⟨hd, ?_, ?_⟩
  · intro hu
    have hdvd : (X i - X j : P) ∣ 1 := isUnit_iff_dvd_one.mp hu
    have he := dvd_iff_collapse.mp hdvd
    change ρ 1 = 0 at he
    exact one_ne_zero (by simpa only [map_one] using he)
  · intro f g h
    have he := dvd_iff_collapse.mp h
    change ρ (f * g) = 0 at he
    rw [map_mul, mul_eq_zero] at he
    exact he.imp dvd_iff_collapse.mpr dvd_iff_collapse.mpr

private lemma square_difference_dvd {i j : Fin (n + 1)} (hij : i ≠ j) {f : P}
    (hf : f.IsSymmetric) (hd : X i - X j ∣ f) : (X i - X j)^2 ∣ f := by
  obtain ⟨g, rfl⟩ := hd
  let e := Equiv.swap i j
  let ρ : P →ₐ[ℂ] P := rename (fun k => if k = i then j else k)
  have hre : (rename e : P →ₐ[ℂ] P) (X i - X j) = -(X i - X j) := by
    simp [e, neg_sub]
  have he := hf e
  rw [map_mul, hre, neg_mul, ← mul_neg] at he
  have hg : -rename e g = g :=
    mul_left_cancel₀ (prime_difference hij).ne_zero he
  have hcomp : ρ.comp (rename (R := ℂ) e) = ρ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, ρ, rename_X]
    by_cases hki : k = i
    · subst k
      simp [e, hij.symm]
    by_cases hkj : k = j
    · subst k
      simp [e, hij.symm]
    simp [e, Equiv.swap_apply_of_ne_of_ne hki hkj, hki]
  have hzero : ρ g = 0 := by
    have h := congrArg ρ hg
    have h' : ρ (rename e g) = ρ g := DFunLike.congr_fun hcomp g
    rw [map_neg, h'] at h
    have hm : (2 : P) * ρ g = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have hdiv : X i - X j ∣ g := dvd_iff_collapse.mpr hzero
  rw [pow_two]
  exact mul_dvd_mul_left _ hdiv

private lemma numerator_difference_dvd (q : QParameter) (t : TParameter) (r : ℕ)
    (f : P) {i j : Fin (n + 1)} (hij : i ≠ j) :
    X i - X j ∣ macdonaldDifferenceNumerator n q t r f := by
  rw [numerator_eq]
  apply Finset.dvd_sum
  intro I _
  apply dvd_mul_of_dvd_left
  by_cases hI : i ∈ I ∧ j ∉ I
  · have hJI : ¬(j ∈ I ∧ i ∉ I) := fun h => h.2 hI.1
    have hfac : factor (t.1 : ℂ) I j i = -(X i - X j) := by simp [factor, hJI]
    have hd : X i - X j ∣ factor (t.1 : ℂ) I j i := by rw [hfac, dvd_neg]
    exact hd.trans ((Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij,
      Finset.mem_univ _⟩)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
  · have hfac : factor (t.1 : ℂ) I i j = X i - X j := by simp [factor, hI]
    rw [← hfac]
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm,
      Finset.mem_univ _⟩)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private lemma lt_pair_nondvd {a b : Fin (n + 1) × Fin (n + 1)}
    (ha : a.1 < a.2) (hb : b.1 < b.2) (hab : a ≠ b) :
    ¬(X a.1 - X a.2 : P) ∣ X b.1 - X b.2 := by
  intro h
  have hc := dvd_iff_collapse.mp h
  simp only [map_sub, rename_X, sub_eq_zero] at hc
  have hidx := X_injective hc
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  dsimp at ha hb hidx
  apply hab
  by_cases hk : k = i <;> by_cases hl : l = i <;>
    simp only [hk, hl, ite_true, ite_false] at hidx <;>
    first | exact Prod.ext hk.symm hidx | exfalso; omega

private lemma dvd_prod_squares (s : Finset (Fin (n + 1) × Fin (n + 1)))
    (hs : ∀ a ∈ s, a.1 < a.2) (f : P)
    (hf : ∀ a ∈ s, (X a.1 - X a.2)^2 ∣ f) :
    (∏ a ∈ s, (X a.1 - X a.2)^2) ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨g, rfl⟩ := hf a (Finset.mem_insert_self _ _)
    apply mul_dvd_mul_left
    apply ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    intro b hb
    have hba : b ≠ a := fun e => ha (e ▸ hb)
    have hb' := hs b (Finset.mem_insert_of_mem hb)
    have hp := prime_difference hb'.ne
    exact hp.pow_dvd_of_dvd_mul_left 2
      (fun h => lt_pair_nondvd hb' (hs a (Finset.mem_insert_self _ _)) hba
        (hp.dvd_of_dvd_pow h))
      (hf b (Finset.mem_insert_of_mem hb))

private lemma denominator_eq_prod_pairs :
    macdonaldDifferenceDenominator n =
      ∏ a ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun a : Fin (n + 1) × Fin (n + 1) => a.1 < a.2),
        (-(X a.1 - X a.2)^2) := by
  let F : Fin (n + 1) × Fin (n + 1) → P := fun a =>
    if a.1 = a.2 then 1 else X a.1 - X a.2
  have hprod : macdonaldDifferenceDenominator n = ∏ a, F a := by
    rw [Fintype.prod_prod_type]
    unfold macdonaldDifferenceDenominator
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [F, ite_true, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    simp [eq_comm (a := i), Finset.ne_of_mem_erase hj]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not _ (fun a : Fin (n + 1) × Fin (n + 1) => a.1 < a.2)]
  have hreverse :
      (∏ a ∈ Finset.univ.filter (fun a : Fin (n + 1) × Fin (n + 1) => ¬a.1 < a.2), F a) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin (n + 1) × Fin (n + 1) => a.1 < a.2), F a.swap := by
    have heq : (Finset.univ.filter (fun a : Fin (n + 1) × Fin (n + 1) => ¬a.1 < a.2) :
          Finset (Fin (n + 1) × Fin (n + 1))) =
        Finset.univ.filter (fun a => a.2 < a.1) ∪
          Finset.univ.filter (fun a => a.1 = a.2) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [heq, Finset.prod_union]
    · have hd : (∏ a ∈ Finset.univ.filter (fun a => a.1 = a.2), F a) = 1 :=
        Finset.prod_eq_one fun a ha => by simp [F, (Finset.mem_filter.mp ha).2]
      rw [hd, mul_one]
      exact Finset.prod_equiv (Equiv.prodComm _ _) (by simp) (fun _ _ => rfl)
    · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha he
      exact ha.ne he.symm
  rw [hreverse, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  simp only [F, Prod.fst_swap, Prod.snd_swap, ite_eq_right h.ne, ite_eq_right h.ne']
  ring

/-- On symmetric input the common denominator cancels and the quotient is
symmetric. The proof uses the cleared factors of the shift formula preceding
Borodin–Corwin `prop5`. -/
theorem exists_symmetric_quotient (q : QParameter) (t : TParameter) (r : ℕ)
    {f : P} (hf : f.IsSymmetric) :
    ∃ g : P, g.IsSymmetric ∧
      macdonaldDifferenceNumerator n q t r f = macdonaldDifferenceDenominator n * g := by
  let F := macdonaldDifferenceNumerator n q t r f
  have hF : F.IsSymmetric := numerator_symmetric q t r hf
  -- Each pair leaves an unchanged difference in every summand. Symmetry supplies
  -- the second factor, and primality allows the squares to be multiplied.
  have hdiv :
      (∏ a ∈ Finset.univ.filter (fun a : Fin (n + 1) × Fin (n + 1) => a.1 < a.2),
        (X a.1 - X a.2)^2) ∣ F := by
    apply dvd_prod_squares _ (fun a ha => (Finset.mem_filter.mp ha).2)
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    exact square_difference_dvd h.ne hF (numerator_difference_dvd q t r f h.ne)
  obtain ⟨g, hg⟩ : macdonaldDifferenceDenominator n ∣ F := by
    rw [denominator_eq_prod_pairs]
    have hneg (a : Fin (n + 1) × Fin (n + 1)) :
        -(X a.1 - X a.2 : P)^2 = (-1 : P) * (X a.1 - X a.2)^2 := by rw [neg_one_mul]
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    obtain ⟨g, hg⟩ := hdiv
    refine ⟨(-1 : P) ^ (Finset.univ.filter
      (fun a : Fin (n + 1) × Fin (n + 1) => a.1 < a.2)).card * g, ?_⟩
    rw [hg, ← mul_mul_mul_comm]
    simp [← mul_pow]
  refine ⟨g, ?_, hg⟩
  intro e
  have he := hF e
  rw [hg, map_mul, denominator_symmetric e] at he
  exact mul_left_cancel₀ (macdonaldDifferenceDenominator_ne_zero n) he

local notation "E" => Fin (n + 1) →₀ ℕ

/-- Embed multivariate polynomials in a univariate polynomial ring over the
original ring, giving each term an extra exponent equal to its weight. -/
def weightLift (w : E →+ ℕ) : P →ₐ[ℂ] Polynomial P :=
  AddMonoidAlgebra.lift ℂ (Polynomial P) E
    { toFun := fun a => Polynomial.monomial (w a.toAdd) (monomial a.toAdd 1)
      map_one' := by simp
      map_mul' := by
        intro a b
        change Polynomial.monomial (w (a.toAdd + b.toAdd)) (monomial (a.toAdd + b.toAdd) 1) = _
        simp only [map_add, Polynomial.monomial_mul_monomial, monomial_mul_monomial, mul_one] }

/-- A monomial of weight `w a` becomes a single term of that degree in the
extra variable, with the original monomial as coefficient. -/
theorem weightLift_monomial (w : E →+ ℕ) (a : E) (c : ℂ) :
    weightLift w (monomial a c) = Polynomial.monomial (w a) (monomial a c) := by
  change weightLift w (AddMonoidAlgebra.single a c) = _
  rw [weightLift, AddMonoidAlgebra.lift_single]
  change c • Polynomial.monomial (w a) (monomial a 1) = _
  simp [Polynomial.smul_monomial, smul_monomial]

/-- The degree-`d` coefficient in the extra variable consists of exactly the
original terms of weight `d`, with their coefficients preserved. -/
theorem coeff_coeff_weightLift (w : E →+ ℕ) (f : P) (d : ℕ) (a : E) :
    ((weightLift w f).coeff d).coeff a = if w a = d then f.coeff a else 0 := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, weightLift_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    ← coeffAddMonoidHom_apply, map_sum, apply_ite (coeffAddMonoidHom (R := ℂ) a)]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb
      simp [hb]
  · have hz := notMem_support_iff.mp ha
    simp only [coeffAddMonoidHom_apply, hz, ite_self]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    simp [hba]

/-- Bounding the degree in the extra variable is equivalent to bounding the
weight of every exponent in the original support. -/
theorem natDegree_weightLift_le (w : E →+ ℕ) (f : P) (d : ℕ) :
    (weightLift w f).natDegree ≤ d ↔ ∀ a ∈ f.support, w a ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h a ha
    by_contra! hda
    have hz := congrArg (fun p : P => p.coeff a) (h (w a) hda)
    simp only [coeff_coeff_weightLift, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
    exact (mem_support_iff.mp ha) hz
  · intro h m hm
    ext a
    rw [coeff_coeff_weightLift, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with he
    · exact notMem_support_iff.mp (fun ha => (not_le_of_gt hm) (he ▸ h a ha))
    · rfl

/-- If the original polynomial is homogeneous for the chosen weight, its
image is a single term in the extra variable. -/
theorem weightLift_eq_monomial (w : E →+ ℕ) (f : P) (d : ℕ)
    (h : ∀ a ∈ f.support, w a = d) :
    weightLift w f = Polynomial.monomial d f := by
  apply Polynomial.ext
  intro m
  ext a
  rw [coeff_coeff_weightLift, Polynomial.coeff_monomial]
  by_cases ha : a ∈ f.support
  · rw [h a ha]
    split_ifs <;> simp
  · split_ifs <;> simp [notMem_support_iff.mp ha]

/-- The sum of the individual degree bounds bounds the product. At that
degree the coefficient is the product of the individual coefficients at
their bounds. -/
theorem polynomial_prod_bound {ι : Type*} (s : Finset ι) (G : ι → Polynomial P)
    (b : ι → ℕ) (h : ∀ i ∈ s, (G i).natDegree ≤ b i) :
    (∏ i ∈ s, G i).natDegree ≤ ∑ i ∈ s, b i ∧
      (∏ i ∈ s, G i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (G i).coeff (b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hb := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨Polynomial.natDegree_mul_le_of_le hb hs.1,
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hb hs.1).trans (by rw [hs.2])⟩

/-- A product of univariate monomials adds their degrees and multiplies
their coefficients. -/
theorem prod_monomial {α : Type*} (s : Finset α) (b : α → ℕ) (p : α → P) :
    (∏ i ∈ s, Polynomial.monomial (b i) (p i)) =
      Polynomial.monomial (∑ i ∈ s, b i) (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Polynomial.monomial_mul_monomial]

end DifferenceTriangular
end
end PathLaws.Macdonald
