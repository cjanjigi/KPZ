module

public import PathLaws.Macdonald.CauchyProduct
import all PathLaws.Macdonald.CauchyProduct
import all PathLaws.Macdonald.EigenbasisAux
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial

/-! Replacement derivation for the orthogonality cited in Borodin–Corwin
`MacSymFnSec` (lines 1061–1067), using the Cauchy coefficient identity
`eqn12` (lines 1101–1116) and the shift definition (lines 1412–1428)
as inputs. The interpolation argument derives the
first-operator alphabet intertwining needed for adjointness. -/

@[expose] public section

namespace PathLaws.Macdonald

open Finset KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

section Interpolation

open Polynomial EigenbasisAux
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private lemma weight_singleton (t : F) (x : ι → F) (i : ι) :
    subsetWeight t {i} x = ∏ j ∈ univ.erase i, pairWeight t (x i) (x j) := by
  unfold subsetWeight
  rw [← prod_row i (univ.erase i) (fun a b => pairWeight t (x a) (x b))]
  simp only [mem_singleton, mem_erase, mem_univ, and_true]

omit [DecidableEq ι] in
private lemma interpolation_degree (t : F) (x z : ι → F) (v : Bool × ι → F) :
    ((∏ i, (C t * X - C (x i)) * (X - C (t * z i))) -
      C (t ^ Fintype.card ι) * Lagrange.nodal univ v).degree <
        (univ : Finset (Bool × ι)).card := by
  let f (i : ι) := (C t * X - C (x i)) * (X - C (t * z i))
  have hlinear (i : ι) : (C t * X - C (x i)).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp))
  have hdeg (i : ι) : (f i).natDegree ≤ 2 :=
    (natDegree_mul_le ..).trans (add_le_add (hlinear i) (natDegree_X_sub_C _).le)
  have hcoeff (i : ι) : (f i).coeff 2 = t := by
    change ((C t * X - C (x i)) * (X - C (t * z i))).coeff (1 + 1) = t
    rw [coeff_mul_add_eq_of_natDegree_le (hlinear i) (natDegree_X_sub_C _).le]
    simp [coeff_sub]
  have hcard : (univ : Finset (Bool × ι)).card = Fintype.card ι * 2 := by
    simp [Fintype.card_prod, Nat.mul_comm]
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul, sub_eq_zero]
  change (∏ i, f i).coeff m = _
  obtain he | hlt := eq_or_lt_of_le hm
  · subst m
    have hnodal : (Lagrange.nodal univ v).coeff (univ : Finset (Bool × ι)).card = 1 := by
      rw [← Lagrange.natDegree_nodal (s := univ) (v := v)]
      exact Lagrange.nodal_monic
    rw [hnodal, mul_one, hcard, ← card_univ (α := ι),
      coeff_prod_of_natDegree_le univ f 2 (fun i _ => hdeg i)]
    simp only [hcoeff, prod_const]
  · have htop : (∏ i, f i).natDegree ≤ (univ : Finset (Bool × ι)).card :=
      (natDegree_prod_le ..).trans (by
        rw [hcard]
        exact (sum_le_sum fun i _ => hdeg i).trans_eq (by simp))
    rw [coeff_eq_zero_of_natDegree_lt (htop.trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (Lagrange.natDegree_nodal.trans_lt hlt), mul_zero]

private lemma kernel_ratio_sum (t U : F) (x y : ι → F)
    (ht : t ≠ 0) (ht₁ : t ≠ 1) (hU : U ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hxy : ∀ i j, 1 - t * (x i * y j) * U ≠ 0) :
    (∑ i, subsetWeight t {i} x * ∏ j, (1 - (x i * y j) * U) / (1 - t * (x i * y j) * U)) =
      ∑ j, subsetWeight t {j} y * ∏ i, (1 - (x i * y j) * U) / (1 - t * (x i * y j) * U) := by
  let z (j : ι) := (t * y j * U)⁻¹
  have hz (j : ι) : t * y j * U ≠ 0 := mul_ne_zero (mul_ne_zero ht (hy j)) hU
  have hzi : Function.Injective z := fun i j h =>
    hyi (mul_left_cancel₀ ht (mul_right_cancel₀ hU (inv_injective h)))
  have hxz (i j : ι) : x i ≠ z j := by
    intro h
    apply hxy i j
    rw [h]
    have he : t * (z j * y j) * U = z j * (t * y j * U) := by ring
    rw [he, inv_mul_cancel₀ (hz j), sub_self]
  let v (p : Bool × ι) := if p.1 then z p.2 else x p.2
  have hvi : Function.Injective v := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    cases b <;> cases c
    · exact Prod.ext rfl (hxi h)
    · exact False.elim (hxz i j h)
    · exact False.elim (hxz j i h.symm)
    · exact Prod.ext rfl (hzi h)
  have hv (p : Bool × ι) : v p ≠ 0 := by
    rcases p with ⟨b, i⟩
    cases b
    · exact hx i
    · exact inv_ne_zero (hz i)
  let A : F[X] := ∏ i, (C t * X - C (x i)) * (X - C (t * z i))
  let P := A - C (t ^ Fintype.card ι) * Lagrange.nodal univ v
  -- Subtract the leading nodal polynomial so the remainder has lower degree
  -- and vanishes at zero.
  have hzero : P.eval 0 = 0 := by
    simp only [P, A, eval_sub, eval_mul, eval_C, eval_prod, eval_X, mul_zero, zero_sub,
      Lagrange.eval_nodal, Fintype.prod_prod_type, Fintype.prod_bool, v, Bool.false_eq_true,
      ite_true, ite_false, sub_eq_zero]
    calc
      _ = ∏ i, t * (-x i * -z i) := prod_congr rfl fun i _ => by ring
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, prod_mul_distrib, mul_comm (∏ i, -x i) (∏ i, -z i)]
  have hsum := weighted_values_sum_zero v hvi hv P (interpolation_degree t x z v) hzero
  have hval (p : Bool × ι) : P.eval (v p) = A.eval (v p) := by
    simp [P, Lagrange.eval_nodal_at_node (mem_univ p)]
  simp_rw [hval, Fintype.sum_prod_type, Fintype.sum_bool, prod_erase_pair] at hsum
  have hcross (i j : ι) :
      (x i - t * z j) / (x i - z j) =
        t * ((1 - (x i * y j) * U) / (1 - t * (x i * y j) * U)) := by
    have h₁ : x i - t * z j = -(t * (1 - x i * y j * U)) / (t * y j * U) := by
      dsimp only [z]
      field_simp [hy j]
      ring
    have h₂ : x i - z j = -(1 - t * (x i * y j) * U) / (t * y j * U) := by
      dsimp only [z]
      field_simp [hy j]
      ring
    rw [h₁, h₂, div_div_div_cancel_right₀ (hz j), neg_div_neg_eq, mul_div_assoc]
  have hreverse (i j : ι) :
      (t * z j - x i) / (z j - x i) = (x i - t * z j) / (x i - z j) := by
    rw [← neg_div_neg_eq (x i - t * z j) (x i - z j), neg_sub, neg_sub]
  have hyweight (i j : ι) (h : i ≠ j) :
      (z i - t * z j) / (z i - z j) = pairWeight t (y i) (y j) := by
    have hn : y i - y j ≠ 0 := sub_ne_zero.mpr (hyi.ne h)
    unfold pairWeight
    have h₁ : z i - t * z j = -(t * y i - y j) / (t * y i * y j * U) := by
      dsimp only [z]
      field_simp [hy i, hy j]
      ring
    have h₂ : z i - z j = -(y i - y j) / (t * y i * y j * U) := by
      dsimp only [z]
      field_simp [hy i, hy j]
      ring
    rw [h₁, h₂, div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero ht (hy i)) (hy j)) hU),
      neg_div_neg_eq]
  have hsplit (w : F) :
      A.eval w = (∏ i, (t * w - x i)) * ∏ i, (w - t * z i) := by
    simp only [A, eval_prod, eval_mul, eval_sub, eval_C, eval_X, prod_mul_distrib]
  -- At the nodes of each alphabet one factor supplies the respective sign.
  have hleft (i : ι) :
      A.eval (x i) /
        (x i * ((∏ j ∈ univ.erase i, (x i - x j)) * ∏ j, (x i - z j))) =
      ((t - 1) * t ^ Fintype.card ι) *
        (subsetWeight t {i} x * ∏ j, (1 - (x i * y j) * U) / (1 - t * (x i * y j) * U)) := by
    rw [hsplit, ← mul_prod_erase univ (fun j => t * x i - x j) (mem_univ i),
      show t * x i - x i = (t - 1) * x i by ring,
      mul_assoc (t - 1), mul_left_comm (t - 1), mul_assoc (x i), mul_div_mul_left _ _ (hx i),
      mul_assoc (t - 1), mul_div_assoc (t - 1), mul_div_mul_comm,
      ← prod_div_distrib, ← prod_div_distrib, weight_singleton]
    simp_rw [hcross, prod_mul_distrib, prod_const, card_univ, pairWeight]
    ring
  have hright (i : ι) :
      A.eval (z i) /
        (z i * ((∏ j ∈ univ.erase i, (z i - z j)) * ∏ j, (z i - x j))) =
      -((t - 1) * t ^ Fintype.card ι) *
        (subsetWeight t {i} y * ∏ j, (1 - (x j * y i) * U) / (1 - t * (x j * y i) * U)) := by
    rw [hsplit, ← mul_prod_erase univ (fun j => z i - t * z j) (mem_univ i),
      show z i - t * z i = z i * -(t - 1) by ring]
    rw [show (∏ j, (t * z i - x j)) * (z i * -(t - 1) * ∏ j ∈ univ.erase i, (z i - t * z j)) =
        z i * (-(t - 1) * ((∏ j ∈ univ.erase i, (z i - t * z j)) * ∏ j, (t * z i - x j))) by ring,
      mul_div_mul_left _ _ (inv_ne_zero (hz i)), mul_div_assoc, mul_div_mul_comm,
      ← prod_div_distrib, ← prod_div_distrib,
      weight_singleton]
    simp_rw [hreverse, hcross, prod_mul_distrib, prod_const, card_univ]
    rw [prod_congr rfl fun j hj => hyweight i j (ne_of_mem_erase hj).symm]
    ring
  simp only [v, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true] at hsum
  simp_rw [hleft, hright, ← mul_sum] at hsum
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ht₁) (pow_ne_zero (Fintype.card ι) ht))
    (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm, ← neg_mul]; exact hsum))

end Interpolation

section Kernel

open PowerSeries EigenbasisAux

variable {N d : ℕ}
local notation "V" => Fin (N + 1)
local notation "P" => MvPolynomial V ℂ
local notation "S" => PowerSeries ℂ
local notation "K" => FractionRing S

private def factorSeries (q : QParameter) (t : TParameter) (c : ℂ) : S :=
  rescale c (PowerSeries.mk (qBinomialCoeff q (t.1 : ℂ)))

private def kernelSeries (q : QParameter) (t : TParameter) (x y : V → ℂ) : S :=
  ∏ i, ∏ j, factorSeries q t (x i * y j)

private lemma eval_psum (x : V → ℂ) (r : ℕ) :
    MvPolynomial.eval x (MvPolynomial.psum V ℂ r) = ∑ i, x i ^ r := by
  simp [MvPolynomial.psum]

private lemma coeff_kernelSeries (q : QParameter) (t : TParameter) (x y : V → ℂ) :
    coeff d (kernelSeries q t x y) =
      ∑ nu : Nat.Partition d,
        MvPolynomial.eval x (MvPolynomial.psumPart V ℂ nu) *
          MvPolynomial.eval y (MvPolynomial.psumPart V ℂ nu) / macdonaldZ q t nu := by
  classical
  have hf (c : ℂ) : factorSeries q t c =
      PowerSeries.mk (fun n => algebraMap ℂ ℂ (qBinomialCoeff q (t.1 : ℂ) n) * c ^ n) := by
    ext n
    simp [factorSeries, coeff_rescale, coeff_mk, mul_comm]
  rw [kernelSeries, ← Fintype.prod_prod_type']
  -- Collect the product's degree coefficient by the multiplicities of a partition.
  simp_rw [hf]
  rw [coeff_prod_qBinomial_eq_prod_exp, coeff_prod_exp_partitions]
  apply sum_congr rfl
  intro nu _
  simp only [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map,
    MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X, Function.comp_apply]
  rw [prod_multiset_map_count, prod_multiset_map_count, macdonaldZ, ← prod_mul_distrib,
    ← prod_div_distrib]
  apply prod_congr rfl
  intro r _
  simp only [Function.comp_apply, ← mul_pow]
  have hsum : (∑ p : V × V, (x p.1 * y p.2) ^ r) =
      (∑ i, x i ^ r) * ∑ j, y j ^ r := by
    simp only [Fintype.sum_prod_type, mul_pow, ← mul_sum, ← sum_mul]
  rw [hsum, eval_psum, eval_psum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply,
    div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, mul_pow, one_mul]
  rw [map_inv₀, map_natCast]
  ring

private lemma factorSeries_shift (q : QParameter) (t : TParameter) (c : ℂ) :
    factorSeries q t ((q.1 : ℂ) * c) * (1 - C ((t.1 : ℂ) * c) * X) =
      factorSeries q t c * (1 - C c * X) := by
  have hc (a : ℂ) : rescale c (C a) = C a := by
    ext n
    by_cases hn : n = 0 <;> simp [coeff_rescale, coeff_C, hn]
  have h := congrArg (fun f : S => rescale c f) (exp_cauchyLog_shift q t)
  simp only [exp_cauchyLog, map_mul, map_sub, map_one, hc, rescale_X, rescale_rescale] at h
  rw [← mul_assoc (C (t.1 : ℂ)), ← map_mul] at h
  exact h

private lemma kernelSeries_intertwine (q : QParameter) (t : TParameter) (ht : t.1 ≠ 0)
    (x y : V → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hx₀ : ∀ i, x i ≠ 0) (hy₀ : ∀ i, y i ≠ 0) :
    (∑ i, subsetWeight (t.1 : ℂ) {i} x •
      kernelSeries q t (scale (q.1 : ℂ) {i} x) y) =
    ∑ j, subsetWeight (t.1 : ℂ) {j} y •
      kernelSeries q t x (scale (q.1 : ℂ) {j} y) := by
  classical
  let e : S →+* K := algebraMap S K
  let c : ℂ →+* K := e.comp C
  have he : Function.Injective e := IsFractionRing.injective S K
  have hc : Function.Injective c := he.comp (fun _ _ h => by simpa using congrArg constantCoeff h)
  have hden (v : ℂ) : (1 - C v * X : S) ≠ 0 := fun h => by
    have h₀ := congrArg (constantCoeff (R := ℂ)) h
    simp at h₀
  have he₀ {v : S} (hv : v ≠ 0) : e v ≠ 0 := by simpa only [map_zero] using he.ne hv
  have hc₀ {v : ℂ} (hv : v ≠ 0) : c v ≠ 0 := by simpa only [map_zero] using hc.ne hv
  -- A singleton q-shift changes only one row or column of the Cauchy product.
  have hshift (v : ℂ) :
      e (factorSeries q t ((q.1 : ℂ) * v)) =
        e (factorSeries q t v) * e (1 - C v * X) / e (1 - C ((t.1 : ℂ) * v) * X) := by
    apply (eq_div_iff (he₀ (hden _))).mpr
    rw [← map_mul, factorSeries_shift, map_mul]
  let ratio (v : ℂ) : K := e (1 - C v * X) / e (1 - C ((t.1 : ℂ) * v) * X)
  have hrow (u w : V → ℂ) (i : V) :
      e (kernelSeries q t (scale (q.1 : ℂ) {i} u) w) =
        e (kernelSeries q t u w) * ∏ j, ratio (u i * w j) := by
    have hsplit (f : V → K) : (∏ j, f j) = f i * ∏ j ∈ univ.erase i, f j :=
      (mul_prod_erase univ f (mem_univ i)).symm
    simp only [kernelSeries, map_prod]
    rw [hsplit, hsplit (fun a => ∏ j, e (factorSeries q t (u a * w j)))]
    have hother : (∏ a ∈ univ.erase i,
        ∏ j, e (factorSeries q t (scale (q.1 : ℂ) {i} u a * w j))) =
        ∏ a ∈ univ.erase i, ∏ j, e (factorSeries q t (u a * w j)) := by
      exact prod_congr rfl fun a ha => by simp [scale, ne_of_mem_erase ha]
    rw [hother]
    have hfactor (v : ℂ) : e (factorSeries q t ((q.1 : ℂ) * v)) =
        e (factorSeries q t v) * ratio v := by
      change _ = e (factorSeries q t v) * (e (1 - C v * X) / e (1 - C ((t.1 : ℂ) * v) * X))
      rw [hshift, mul_div_assoc]
    simp only [scale, mem_singleton_self, ite_true, mul_assoc (q.1 : ℂ), hfactor,
      prod_mul_distrib]
    ring
  have hsym (u w : V → ℂ) : kernelSeries q t u w = kernelSeries q t w u := by
    rw [kernelSeries, kernelSeries, prod_comm]
    simp only [mul_comm]
  have hcol (j : V) :
      e (kernelSeries q t x (scale (q.1 : ℂ) {j} y)) =
        e (kernelSeries q t x y) * ∏ i, ratio (x i * y j) := by
    rw [hsym x _, hrow, hsym y x]
    simp only [mul_comm]
  have hweight (w : V → ℂ) (i : V) :
      c (subsetWeight (t.1 : ℂ) {i} w) =
        subsetWeight (c (t.1 : ℂ)) {i} (c ∘ w) := by
    simp only [weight_singleton, pairWeight, map_prod, map_div₀, map_sub, map_mul,
      Function.comp_apply]
  have hT₀ : (t.1 : ℂ) ≠ 0 := by exact_mod_cast ht
  have hT₁ : (t.1 : ℂ) ≠ 1 := by exact_mod_cast t.2.2.ne
  have hsep (i j : V) : 1 - c (t.1 : ℂ) * ((c ∘ x) i * (c ∘ y) j) * e X ≠ 0 := by
    simpa only [c, RingHom.comp_apply, Function.comp_apply, map_mul, map_one, map_sub]
      using he₀ (hden ((t.1 : ℂ) * (x i * y j)))
  have hrat := kernel_ratio_sum (c (t.1 : ℂ)) (e X) (c ∘ x) (c ∘ y)
    (hc₀ hT₀) (by simpa only [map_one] using hc.ne hT₁)
    (he₀ PowerSeries.X_ne_zero) (fun i => hc₀ (hx₀ i)) (fun i => hc₀ (hy₀ i))
    (hc.comp hx) (hc.comp hy) hsep
  have hratio (u v : ℂ) :
      (1 - c u * c v * e X) / (1 - c (t.1 : ℂ) * (c u * c v) * e X) = ratio (u * v) := by
    simp only [ratio, c, RingHom.comp_apply, map_sub, map_one, map_mul]
  change (∑ i, subsetWeight (c (t.1 : ℂ)) {i} (c ∘ x) * ∏ j,
      (1 - c (x i) * c (y j) * e X) / (1 - c (t.1 : ℂ) * (c (x i) * c (y j)) * e X)) =
    ∑ j, subsetWeight (c (t.1 : ℂ)) {j} (c ∘ y) * ∏ i,
      (1 - c (x i) * c (y j) * e X) / (1 - c (t.1 : ℂ) * (c (x i) * c (y j)) * e X) at hrat
  simp_rw [hratio, ← hweight] at hrat
  change (∑ i, e (C (subsetWeight (t.1 : ℂ) {i} x)) * ∏ j, ratio (x i * y j)) =
    ∑ j, e (C (subsetWeight (t.1 : ℂ) {j} y)) * ∏ i, ratio (x i * y j) at hrat
  apply he
  simp only [map_sum, PowerSeries.smul_eq_C_mul, map_mul, hrow, hcol]
  simp only [mul_left_comm _ (e (kernelSeries q t x y)), ← mul_sum]
  exact congrArg (e (kernelSeries q t x y) * ·) hrat

private lemma eval_on_distinct {p g : P}
    (h : ∀ x : V → ℂ, Function.Injective x → (∀ i, x i ≠ 0) →
      MvPolynomial.eval x p = MvPolynomial.eval x g) : p = g := by
  let s (i : V) : Set ℂ := {w | w.re = (i.val : ℝ) + 1}
  -- Disjoint infinite coordinate sets give distinct nonzero nodes and determine a polynomial.
  apply MvPolynomial.funext_set s
  · intro i
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((i.val : ℂ) + 1) + (n : ℂ) * Complex.I) ?_ ?_
    · intro n m he
      simpa using congrArg Complex.im he
    · intro n
      simp [s, Complex.mul_re]
  · intro x hx
    have hre (i : V) : (x i).re = (i.val : ℝ) + 1 := hx i (Set.mem_univ i)
    apply h x
    · intro i j hij
      apply Fin.ext
      have he := congrArg Complex.re hij
      rw [hre, hre, add_left_inj] at he
      exact_mod_cast he
    · intro i hi
      have he := hre i
      rw [hi, Complex.zero_re] at he
      have hp : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
      exact hp.ne' he.symm

private lemma eval_difference_one (q : QParameter) (t : TParameter) (f g : P)
    (hg : macdonaldDifferenceNumerator N q t 1 f = macdonaldDifferenceDenominator N * g)
    (x : V → ℂ) (hx : Function.Injective x) :
    MvPolynomial.eval x g =
      ∑ i, subsetWeight (t.1 : ℂ) {i} x * MvPolynomial.eval (scale (q.1 : ℂ) {i} x) f := by
  classical
  simpa [EigenbasisAux.differenceAction, powersetCard_one, MvPolynomial.aeval_eq_eval] using
    (EigenbasisAux.eval_quotient q t 1 hg x hx)

/-- Borodin–Corwin `eqn12` and the shift definition imply the first difference operator's
alphabet intertwining, which yields adjointness for the power-sum form.
This Lean derivation reconstructs the orthogonality cited in `MacSymFnSec`,
lines 1061–1067, from the Cauchy coefficient identity at lines 1101–1116
and the shift definition at lines 1412–1428. Apply
`DifferenceTriangular.exists_symmetric_quotient` to supply the cleared quotients. -/
theorem macdonaldCauchyDegree_intertwine_one (q : QParameter) (t : TParameter) (ht : t.1 ≠ 0)
    (g : Nat.Partition d → P)
    (hg : ∀ nu, macdonaldDifferenceNumerator N q t 1 (MvPolynomial.psumPart V ℂ nu) =
      macdonaldDifferenceDenominator N * g nu)
    (L R : P →ₗ[ℂ] ℂ) :
    (∑ nu, L (g nu) * R (MvPolynomial.psumPart V ℂ nu) / macdonaldZ q t nu) =
      ∑ nu, L (MvPolynomial.psumPart V ℂ nu) * R (g nu) / macdonaldZ q t nu := by
  let p := MvPolynomial.psumPart V ℂ (n := d)
  let Z := macdonaldZ q t (d := d)
  have hxy (x y : V → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
      (hx₀ : ∀ i, x i ≠ 0) (hy₀ : ∀ i, y i ≠ 0) :
      (∑ nu, MvPolynomial.eval x (g nu) * MvPolynomial.eval y (p nu) / Z nu) =
        ∑ nu, MvPolynomial.eval x (p nu) * MvPolynomial.eval y (g nu) / Z nu := by
    -- Take the degree-d coefficient of the full shifted-series equality.
    have h := congrArg (coeff d) (kernelSeries_intertwine q t ht x y hx hy hx₀ hy₀)
    simp only [map_sum, map_smul, smul_eq_mul, coeff_kernelSeries] at h
    simp_rw [eval_difference_one q t _ _ (hg _) x hx, eval_difference_one q t _ _ (hg _) y hy,
      sum_mul, mul_sum, Finset.sum_div]
    simp only [p, Z, mul_sum, mul_div_assoc, mul_assoc, mul_left_comm] at h ⊢
    rw [sum_comm (s := (univ : Finset (Nat.Partition d))),
      sum_comm (s := (univ : Finset (Nat.Partition d)))]
    exact h
  have hy (x : V → ℂ) (hx : Function.Injective x) (hx₀ : ∀ i, x i ≠ 0) :
      (∑ nu, (MvPolynomial.eval x (g nu) / Z nu) • p nu) =
        ∑ nu, (MvPolynomial.eval x (p nu) / Z nu) • g nu := by
    apply eval_on_distinct
    intro y hy hy₀
    simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul, div_mul_eq_mul_div]
      using hxy x y hx hy hx₀ hy₀
  have hR : (∑ nu, (R (p nu) / Z nu) • g nu) = ∑ nu, (R (g nu) / Z nu) • p nu := by
    apply eval_on_distinct
    intro x hx hx₀
    have h := congrArg R (hy x hx hx₀)
    simp only [map_sum, map_smul] at h
    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    simp only [smul_eq_mul, div_mul_eq_mul_div] at h ⊢
    simpa only [mul_comm (R (p _)), mul_comm (R (g _))] using h
  have h := congrArg L hR
  simpa only [map_sum, map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm, mul_div_assoc] using h

end Kernel
end
end PathLaws.Macdonald
