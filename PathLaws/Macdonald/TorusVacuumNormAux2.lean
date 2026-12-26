/-
The tensor Lagrange coefficient formula below is adapted from Google DeepMind PaperLib
(Apache-2.0), PaperLib/RingTheory/MvPolynomial/CombinatorialNullstellensatz.lean,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819.
The lemmas and their imports and proof scripts are adapted to this package.
-/
module

public import PathLaws.Macdonald.TorusPreliminaries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular

/-! The finite q-Dyson calculation for the approved replacement derivation of
Borodin–Corwin `9ex1d`. -/

@[expose] public section

open scoped BigOperators
open Finset KPZErgodicity.GridTail MvPolynomial

namespace PathLaws.Macdonald

noncomputable section

open scoped Polynomial in
/-- The Lagrange monomial moment `∑ α ∈ U, α ^ k / ∏ c ∈ U.erase α, (α - c)` equals `1` if `k = d`
and `0` if `k < d`. -/
private theorem sum_pow_div_prod_sub_eq {K : Type*} [Field K] [DecidableEq K] {U : Finset K}
    {k d : ℕ} (hU : U.card = d + 1) (hk : k ≤ d) :
    (∑ α ∈ U, α ^ k / ∏ c ∈ U.erase α, (α - c)) = if k = d then (1 : K) else 0 := by
  have hdeg : ((Polynomial.X : Polynomial K) ^ k).degree < U.card := by
    rw [Polynomial.degree_X_pow, hU]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hcoeff := Lagrange.coeff_eq_sum (s := U) (v := id)
    (P := (Polynomial.X : Polynomial K) ^ k) Function.injective_id.injOn hdeg
  rw [hU, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at hcoeff
  simpa [Polynomial.eval_pow, Polynomial.eval_X, eq_comm] using hcoeff.symm


/-- **Karasev–Petrov Quantitative Combinatorial Nullstellensatz**: over a field `K` and a finite
index type `σ`, if `P.totalDegree ≤ ∑ i : σ, d i` and `(U i).card = d i + 1` for every `i : σ`,
then the coefficient of `∏ i, X i ^ d i` in `P` equals the Lagrange-weighted sum of `P.eval α`
over `Fintype.piFinset U`. -/
theorem coeff_eq_sum_eval_div_prod {K σ : Type*} [Field K] [DecidableEq K] [Fintype σ]
    [DecidableEq σ] {P : MvPolynomial σ K} {d : σ → ℕ} (hdeg : P.totalDegree ≤ ∑ i : σ, d i)
    {U : σ → Finset K} (hU : ∀ i : σ, (U i).card = d i + 1) :
    P.coeff (Finsupp.equivFunOnFinite.symm d) =
      ∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, ∏ c ∈ (U i).erase (α i), (α i - c) := by
  let D : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  let w : σ → K → K := fun i a ↦ ∏ c ∈ (U i).erase a, (a - c)
  have h_eval (α : σ → K) :
      P.eval α / (∏ i : σ, w i (α i)) =
        ∑ e ∈ P.support, P.coeff e * ∏ i : σ, (α i ^ e i / w i (α i)) := by
    conv_lhs => rw [P.as_sum, map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _he ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← div_eq_mul_inv,
      mul_div_assoc, ← Finset.prod_div_distrib]
  have h_swap :
      (∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, w i (α i)) =
        ∑ e ∈ P.support, P.coeff e * ∏ i : σ, ∑ a ∈ U i, a ^ e i / w i a := by
    simp_rw [h_eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _he ↦ ?_
    rw [← Finset.mul_sum, ← Finset.prod_univ_sum U (fun i a ↦ a ^ e i / w i a)]
  rw [show (∑ α ∈ Fintype.piFinset U,
      P.eval α / ∏ i : σ, ∏ c ∈ (U i).erase (α i), (α i - c)) =
      ∑ α ∈ Fintype.piFinset U, P.eval α / ∏ i : σ, w i (α i) from rfl, h_swap]
  have h_term (e : σ →₀ ℕ) (he : e ∈ P.support) :
      P.coeff e * (∏ i : σ, ∑ a ∈ U i, a ^ e i / w i a) =
        if e = D then P.coeff D else 0 := by
    split_ifs with heD
    · subst heD
      have hprod : (∏ i : σ, ∑ a ∈ U i, a ^ D i / w i a) = 1 :=
        Finset.prod_eq_one fun i _hi ↦ by
          have hi_eq : D i = d i := rfl
          simpa [w, hi_eq] using sum_pow_div_prod_sub_eq (hU i) (le_of_eq hi_eq)
      rw [hprod, mul_one]
    · have hsum_le : ∑ i : σ, e i ≤ ∑ i : σ, d i := by
        have h_e : e.sum (fun _ k ↦ k) = ∑ i : σ, e i :=
          Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)
        exact h_e ▸ (le_totalDegree he).trans hdeg
      have hex : ∃ i₀ : σ, e i₀ < d i₀ := by
        by_contra hno
        push Not at hno
        have hlt_false : ∀ i : σ, ¬ (d i < e i) := by
          intro i hlt
          have hsum_lt : ∑ j : σ, d j < ∑ j : σ, e j :=
            Finset.sum_lt_sum (fun j _hj ↦ hno j) ⟨i, Finset.mem_univ i, hlt⟩
          exact (not_lt_of_ge hsum_le) hsum_lt
        have heq : ∀ i : σ, e i = d i := fun i ↦ Nat.le_antisymm (not_lt.mp (hlt_false i)) (hno i)
        exact heD (Finsupp.ext fun i ↦ heq i)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∑ a ∈ U i₀, a ^ e i₀ / w i₀ a = 0 := by
        have hmom := sum_pow_div_prod_sub_eq (hU i₀) (le_of_lt hi₀)
        simpa [w, hi₀.ne] using hmom
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact notMem_support_iff.mp hmem

end

end PathLaws.Macdonald
