module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Determinant identities for a replacement derivation of Borodin–Corwin `piereEqn`
and the first equation of `prop5`. With one-based indices take xᵢ = q^λᵢ t^(n+1-i),
yⱼ = q^νⱼ t^(n-j), a = t/q. Use a border of ones and ordinary rows
Aⱼᵢ = 1/(xᵢ - yⱼ), Bⱼᵢ = 1/(xᵢ - a yⱼ). If νⱼ = λⱼ + 1, set Aⱼ = 0, Bⱼ = eⱼ.
If νⱼ = λⱼ₊₁, set Aⱼ = eⱼ₊₁, Bⱼ = 0. Let C be B scaled by a off the border.

Later modules identify the products in `piereFormPsi` and
`piereFormPrime` with determinants for row and column choices. Specifically,
ψ(λ/(ν−1_S)) ψ′(ν/(ν−1_S)) is proportional to det(A with rows S from C),
and ψ′((λ+1_T)/λ) ψ((λ+1_T)/ν) to det(A with columns T from C), with the same
constant. The two identities are det_pieri for A,C and det_first_difference for A,B. The reference
set J consists of indices with νⱼ = λⱼ + 1. The two pivot formulas give the
determinant factors needed to compare a free shift with the q-product recurrence. -/

@[expose] public section
namespace PathLaws.Macdonald
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma det_piecewise (A B : Matrix ι ι R) (U : Finset ι) (z : R) :
    (Matrix.of (U.piecewise (z • B + A) A)).det =
      ∑ s ∈ U.powerset, z ^ s.card * (Matrix.of (s.piecewise B A)).det := by
  -- Expand the marked rows and extract their common scalar.
  let d : MultilinearMap R (fun _ : ι => ι → R) R := detRowAlternating.toMultilinearMap
  refine (d.map_piecewise_add (z • (fun i => B i)) (fun i => A i) U).trans ?_
  apply sum_congr rfl
  intro s _
  have h := d.map_piecewise_smul (fun _ => z) (s.piecewise B A) s
  rw [prod_const, smul_eq_mul] at h
  rw [← show d (s.piecewise B A) = (Matrix.of (s.piecewise B A)).det from rfl, ← h]
  apply congrArg d
  funext i
  by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]

private lemma det_border (k : ι) (A : Matrix ι ι R) (x y c : ι → R)
    (hk : ∀ i, A k i = 1)
    (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j) :
    (A.updateRow k x).det =
      ((∑ i, x i) - ∑ j ∈ univ.erase k, y j) * A.det := by
  -- Expand along the columns, then group the contributions by rows.
  have h : (∑ i, x i) * A.det = ∑ j, (A.updateRow j (fun i => x i * A j i)).det := by
    rw [sum_mul]
    simp_rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
      mulVec, dotProduct, transpose_apply]
    rw [sum_comm (s := univ) (t := univ) (f := fun j i => A.adjugate i j * (x i * A j i))]
    apply sum_congr rfl
    intro i _
    rw [det_eq_sum_mul_adjugate_col A i, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sub_mul, h, ← add_sum_erase _ _ (mem_univ k), sum_mul]
  simp only [hk, mul_one]
  apply (eq_sub_iff_add_eq).mpr
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjk := ne_of_mem_erase hj
  -- The constant part gives a repeated row and hence no contribution.
  have hj' : (fun i => x i * A j i) = y j • A j + c j • A k := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, mul_one, ← ha j hjk i]
    ring
  rw [hj', det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    det_updateRow_eq_zero hjk.symm, updateRow_eq_self, mul_zero, add_zero]

private lemma det_piecewise_border (A B : Matrix ι ι R) (k : ι) (v : ι → R) (z : R) :
    ((z • B + A).updateRow k v).det =
      ∑ s ∈ (univ.erase k).powerset, z ^ s.card *
        ((Matrix.of (s.piecewise B A)).updateRow k v).det := by
  have h (s : Finset ι) (hs : s ⊆ univ.erase k) :
      (Matrix.of (s.piecewise B (A.updateRow k v))) =
        (Matrix.of (s.piecewise B A)).updateRow k v := by
    ext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi, ne_of_mem_erase (hs hi)]
    · simp [Finset.piecewise, hi, updateRow_apply]
  have he : Matrix.of ((univ.erase k).piecewise (z • B + A.updateRow k v) (A.updateRow k v)) =
      (z • B + A).updateRow k v := by
    ext i j
    by_cases hi : i = k <;> simp [Finset.piecewise, hi]
  rw [← he, det_piecewise]
  exact sum_congr rfl fun s hs => by rw [h s (mem_powerset.mp hs)]

-- The two expansions of the bordered determinant give the vertical Pieri recursion.
private lemma det_pieri (k : ι) (A B : Matrix ι ι R) (z : R) (hk : B k = A k) :
    (1 + z) * (∑ s ∈ (univ.erase k).powerset, z ^ s.card * (Matrix.of (s.piecewise B A)).det) =
      ∑ s ∈ univ.powerset, z ^ s.card * (Matrix.of (s.piecewise Bᵀ Aᵀ)).det := by
  rw [← det_piecewise, ← det_piecewise]
  have hu : Matrix.of (univ.piecewise (z • Bᵀ + Aᵀ) Aᵀ) = (z • B + A)ᵀ := by
    ext i j; simp [Finset.piecewise]
  rw [hu, det_transpose]
  have he : (z • B + A) = (Matrix.of ((univ.erase k).piecewise (z • B + A) A)).updateRow k
      ((1 + z) • A k) := by
    ext i j
    by_cases hi : i = k
    · subst i
      simp [show B k j = A k j from congrFun hk j, add_mul, add_comm]
    · simp [Finset.piecewise, hi]
  conv_rhs => rw [he, det_updateRow_smul]
  have h0 : (Matrix.of ((univ.erase k).piecewise (z • B + A) A)) k = A k := by funext j; simp [Finset.piecewise]
  rw [← h0, updateRow_eq_self]

-- The shifted Cauchy rows satisfy a common linear relation even at a forced strip.
private lemma det_first_difference (k : ι) (A B : Matrix ι ι R) (x y c : ι → R) (a : R)
    (hk : ∀ i, A k i = 1)
    (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j)
    (hb : ∀ j ≠ k, ∀ i, (x i - a * y j) * B j i = c j) :
    (∏ j ∈ univ.erase k, y j) *
      (∑ s ∈ (univ.erase k).powerset, (-a) ^ s.card *
        (((∑ i, x i) - ∑ j ∈ univ.erase k, if j ∈ s then a * y j else y j) *
          (Matrix.of (s.piecewise B A)).det)) =
      (∏ i, x i) * ∑ s ∈ (univ.erase k).powerset,
        (-1 : R) ^ s.card * (Matrix.of (s.piecewise B A)).det := by
  let U := univ.erase k
  let M (s : Finset ι) := Matrix.of (s.piecewise B A)
  have h0 (s : Finset ι) (hs : s ∈ U.powerset) (i : ι) : M s k i = 1 := by
    have hn := notMem_of_mem_powerset_of_notMem hs (notMem_erase k univ)
    simp [M, Finset.piecewise, hn, hk]
  have h1 (s : Finset ι) (hs : s ∈ U.powerset) :
      ((∑ i, x i) - ∑ j ∈ U, if j ∈ s then a * y j else y j) * (M s).det =
        ((M s).updateRow k x).det := by
    refine (det_border k (M s) x (fun j => if j ∈ s then a * y j else y j) c (h0 s hs) ?_).symm
    intro j hj i
    by_cases hj' : j ∈ s <;> simp [M, Finset.piecewise, hj', ha j hj i, hb j hj i]
  have h2 (s : Finset ι) (hs : s ∈ U.powerset) :
      (M s).det = ((M s).updateRow k (fun _ => 1)).det := by
    rw [← show M s k = fun _ => 1 from funext (h0 s hs), updateRow_eq_self]
  let Y := Function.update y k 1
  have hy : ∏ j, Y j = ∏ j ∈ U, y j := by
    rw [← mul_prod_erase _ _ (mem_univ k), show Y k = 1 from Function.update_self .., one_mul]
    exact prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  -- Row scaling on the left agrees entrywise with column scaling on the right.
  have he : Matrix.of (fun j i => Y j * ((-a • B + A).updateRow k x) j i) =
      Matrix.of (fun j i => x i * (((-1 : R) • B + A).updateRow k (fun _ => 1)) j i) := by
    ext j i
    by_cases hj : j = k
    · subst j; simp [Y]
    · simp [Y, hj]
      linear_combination hb j hj i - ha j hj i
  have hdet := congrArg Matrix.det he
  rw [det_mul_column, det_mul_row, hy, det_piecewise_border, det_piecewise_border] at hdet
  refine Eq.trans (congrArg ((∏ j ∈ U, y j) * ·) (sum_congr rfl fun s hs =>
    congrArg ((-a) ^ s.card * ·) (h1 s hs))) (hdet.trans ?_)
  exact congrArg ((∏ i, x i) * ·) (sum_congr rfl fun s hs =>
    congrArg ((-1 : R) ^ s.card * ·) (h2 s hs).symm)

-- Clear a row or column and remove multiples of the resulting pivot.
private lemma det_pivot (k : ι) (A D : Matrix ι ι R) (u v c : ι → R)
    (hc : c k = 0) (hv : v k = 1)
    (he : ∀ j i, u i * A j i = v j * D j i + c j * D k i) :
    (∏ i, u i) * A.det = (∏ j, v j) * D.det := by
  rw [← det_mul_row, ← det_mul_column]
  apply det_eq_of_forall_row_eq_smul_add_const c k hc
  intro j i
  simpa only [of_apply, hv, one_mul] using he j i

-- Factoring out all dependence on one free lower coordinate leaves the same
-- determinant before and after a shift. Forced rows are allowed to have c = 0.
private lemma det_lower_factor (k j : ι) (A : Matrix ι ι R) (x y c : ι → R)
    (hj : j ≠ k) (hc : c j = 1) (hk : ∀ i, A k i = 1)
    (ha : ∀ l ≠ k, ∀ i, (x i - y l) * A l i = c l) :
    (∏ i, (x i - y j)) * A.det =
      (∏ l ∈ (univ.erase k).erase j, (y l - y j)) *
        ((A.updateRow j (fun _ => 1)).updateRow k x).det := by
  let v (l : ι) := if l = k ∨ l = j then (1 : R) else y l - y j
  let b (l : ι) := if l = j then 0 else if l = k then -y j else c l
  have hv : (∏ l, v l) = ∏ l ∈ (univ.erase k).erase j, (y l - y j) := by
    rw [← prod_erase univ (a := k) (by simp [v]),
      ← prod_erase (univ.erase k) (a := j) (by simp [v])]
    exact prod_congr rfl fun l hl => by
      simp [v, ne_of_mem_erase hl, ne_of_mem_erase (mem_of_mem_erase hl)]
  rw [← hv]
  refine det_pivot j A _ (fun i => x i - y j) v b (by simp [b]) (by simp [v]) ?_
  intro l i
  by_cases h : l = j
  · subst l; simpa [b, v, hj, hc] using ha j hj i
  by_cases h' : l = k
  · subst l; simp [b, v, hj, hj.symm, hk]; ring
  simp [b, v, h, h', hj]
  linear_combination ha l h' i

-- For the upper coordinate, apply the same pivot operation to the transpose.
private lemma det_upper_factor (k m : ι) (A : Matrix ι ι R) (x y c : ι → R)
    (hk : ∀ i, A k i = 1)
    (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j) :
    (∏ j ∈ univ.erase k, (x m - y j)) * A.det =
      (∏ i ∈ univ.erase m, (x m - x i)) *
        (Matrix.of fun i j => if i = m then (if j = k then 1 else c j)
          else if j = k then 0 else A j i).det := by
  let u (j : ι) := if j = k then (1 : R) else x m - y j
  let v (i : ι) := if i = m then (1 : R) else x m - x i
  have hu : (∏ j, u j) = ∏ j ∈ univ.erase k, (x m - y j) := by
    rw [← prod_erase univ (a := k) (by simp [u])]
    exact prod_congr rfl fun l hl => by simp [u, ne_of_mem_erase hl]
  have hv : (∏ i, v i) = ∏ i ∈ univ.erase m, (x m - x i) := by
    rw [← prod_erase univ (a := m) (by simp [v])]
    exact prod_congr rfl fun l hl => by simp [v, ne_of_mem_erase hl]
  rw [← hu, ← hv, ← det_transpose A]
  refine det_pivot m Aᵀ _ u v (fun i => if i = m then 0 else 1) (by simp) (by simp [v]) ?_
  intro i j
  by_cases h : j = k
  · subst j; by_cases hi : i = m <;> simp [hi, u, v, hk]
  by_cases hi : i = m
  · subst i; simpa [h, u, v] using ha j h m
  simp [hi, h, u, v]
  linear_combination ha j h i

open Polynomial in
-- The reference determinant stays nonzero when some rows are forced.
private lemma det_reference_ne_zero {K : Type*} [Field K] (k : ι) (A : Matrix ι ι K)
    (x y c : ι → K) (hx : Function.Injective x) (hy : Set.InjOn y ↑(univ.erase k))
    (hk : ∀ i, A k i = 1) (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j)
    (hn : ∀ j ≠ k, ∃ i, A j i ≠ 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let U := univ.erase k
  have hw' (i : ι) : w k + ∑ j ∈ U, w j * A j i = 0 := by
    have e := congrFun hwA i
    change ∑ j, w j * A j i = 0 at e
    rwa [← add_sum_erase _ _ (mem_univ k), hk, mul_one] at e
  -- Clear all poles. The resulting polynomial has more roots than its degree.
  let D (s : Finset ι) := ∏ j ∈ s, (X - C (y j))
  let P := C (w k) * D U + ∑ j ∈ U, C (w j * c j) * D (U.erase j)
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx
    · intro i
      simp only [P, D, eval_add, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_finsetSum]
      have e := congrArg (· * ∏ j ∈ U, (x i - y j)) (hw' i)
      rw [zero_mul, add_mul, sum_mul] at e
      refine Eq.trans ?_ e
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [← mul_prod_erase _ _ hj, ← ha j (ne_of_mem_erase hj) i]
      ring
    · have hd (s : Finset ι) : (D s).natDegree ≤ s.card := by
        simp [D]
      have hl : U.card < Fintype.card ι := by
        rw [← card_univ]
        exact card_erase_lt_of_mem (mem_univ k)
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact ((natDegree_C_mul_le _ _).trans (hd U)).trans_lt hl
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) hl
        exact fun j _ => (natDegree_C_mul_le _ _).trans ((hd _).trans (card_erase_le ..))
  -- Evaluation at each pole isolates the coefficient of its ordinary row.
  have hc (j : ι) (hj : j ∈ U) : w j * c j = 0 := by
    have e := congrArg (Polynomial.eval (y j)) hP
    simp only [P, D, eval_add, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_finsetSum,
      eval_zero] at e
    rw [prod_eq_zero hj (sub_self _), mul_zero, zero_add, sum_eq_single_of_mem j hj] at e
    · exact (mul_eq_zero.mp e).resolve_right (prod_ne_zero_iff.mpr fun l hl =>
        sub_ne_zero.mpr fun he => ne_of_mem_erase hl (hy (mem_of_mem_erase hl) hj he.symm))
    · intro l _ hlj
      rw [prod_eq_zero (mem_erase.mpr ⟨hlj.symm, hj⟩) (sub_self _), mul_zero]
  have hk0 : w k = 0 := by
    have e := sum_eq_zero (s := U) (f := fun j => C (w j * c j) * D (U.erase j))
      fun j hj => by rw [hc j hj, map_zero, zero_mul]
    unfold P at hP
    rw [e, add_zero] at hP
    exact C_eq_zero.mp ((mul_eq_zero.mp hP).resolve_right (monic_prod_X_sub_C y U).ne_zero)
  -- Each column meets at most one of the remaining forced rows.
  have hzero (j : ι) (hj : j ∈ U) (i : ι) (hne : x i ≠ y j) : w j * A j i = 0 := by
    apply (mul_eq_zero.mp (show (x i - y j) * (w j * A j i) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hne)
    rw [mul_left_comm, ha j (ne_of_mem_erase hj), hc j hj]
  apply hw
  funext j
  by_cases hj : j = k
  · exact hj.symm ▸ hk0
  have hj' : j ∈ U := mem_erase.mpr ⟨hj, mem_univ _⟩
  obtain ⟨i, hi⟩ := hn j hj
  change w j = 0
  suffices w j * A j i = 0 from (mul_eq_zero.mp this).resolve_right hi
  by_cases he : x i = y j
  · have e := hw' i
    rw [hk0, zero_add, sum_eq_single_of_mem j hj'] at e
    · exact e
    · exact fun l hl hlj => hzero l hl i fun h' => hlj (hy hl hj' (h'.symm.trans he))
  exact hzero j hj' i he

-- On the forced reference strip the row and column selections agree in determinant.
private lemma det_reference_eq (A B : Matrix ι ι R) (J : Finset ι)
    (ha : ∀ j ∈ J, ∀ i, A j i = 0)
    (hb : ∀ j ∈ J, ∀ i ≠ j, B j i = 0) :
    (Matrix.of (J.piecewise B A)).det = (Matrix.of (J.piecewise Bᵀ Aᵀ)).det := by
  rw [← det_transpose (Matrix.of (J.piecewise Bᵀ Aᵀ)), det_apply, det_apply]
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases h : ∀ j ∈ J, σ j = j
  · apply prod_congr rfl
    intro i _
    have he : σ i ∈ J ↔ i ∈ J := by
      refine ⟨fun hi => ?_, fun hi => by rwa [h i hi]⟩
      rwa [σ.injective (h (σ i) hi)] at hi
    by_cases hi : i ∈ J <;> simp [Finset.piecewise, he, hi]
  push Not at h
  obtain ⟨j, hj, hn⟩ := h
  have hne : σ.symm j ≠ j := fun e => hn (by simpa [e] using (σ.apply_symm_apply j))
  trans 0
  · apply prod_eq_zero (mem_univ (σ.symm j))
    simp [Finset.piecewise, hj, hb j hj _ hne]
  · symm
    apply prod_eq_zero (mem_univ (σ.symm j))
    by_cases hi : σ.symm j ∈ J <;> simp [Finset.piecewise, hi, hb j hj _ hne, ha j hj]

variable {K : Type*} [Field K]

-- After changing the free lower coordinate, the modified determinant
-- has the same residual as the original one. No determinant is divided out.
private lemma det_lower_step (k m : ι) (A B : Matrix ι ι K) (x y c : ι → K) (z : K)
    (hm : m ≠ k) (hc : c m = 1) (hk : ∀ i, A k i = 1)
    (he : ∀ i ≠ m, B i = A i)
    (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j)
    (hb : ∀ i, (x i - z) * B m i = 1)
    (hx : ∀ i, x i ≠ z)
    (hy : ∀ j ∈ (univ.erase k).erase m, y j ≠ y m) :
    B.det = A.det * (∏ j ∈ (univ.erase k).erase m, (y j - z) / (y j - y m)) *
      (∏ i, (x i - y m) / (x i - z)) := by
  let Y := Function.update y m z
  have hBk (i : ι) : B k i = 1 := by rw [he k hm.symm, hk]
  have hB (j : ι) (hj : j ≠ k) (i : ι) : (x i - Y j) * B j i = c j := by
    by_cases hjm : j = m
    · subst j; simpa only [Y, Function.update_self, hc] using hb i
    · rw [he j hjm]
      simpa only [Y, Function.update_of_ne hjm] using ha j hj i
  have hres : ((B.updateRow m (fun _ => 1)).updateRow k x) =
      ((A.updateRow m (fun _ => 1)).updateRow k x) := by
    ext j i
    by_cases hj : j = k
    · simp [hj]
    by_cases ej : j = m
    · subst j; simp [hm]
    · simp [hj, ej, he j ej]
  have h₁ := det_lower_factor k m A x y c hm hc hk ha
  have h₂ := det_lower_factor k m B x Y c hm hc hBk hB
  let U := (univ.erase k).erase m
  have hY : (∏ j ∈ U, (Y j - Y m)) = ∏ j ∈ U, (y j - z) := by
    exact prod_congr rfl fun j hj => by simp [Y, ne_of_mem_erase hj]
  rw [hres, hY, show Y m = z from Function.update_self ..] at h₂
  rw [prod_div_distrib, prod_div_distrib]
  -- Cancel the nonzero coordinate differences shared with the original determinant.
  have hx' : (∏ i, (x i - z)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i)
  have hy' : (∏ j ∈ U, (y j - y m)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy j hj)
  change B.det = A.det * ((∏ j ∈ U, (y j - z)) / ∏ j ∈ U, (y j - y m)) *
    ((∏ i, (x i - y m)) / ∏ i, (x i - z))
  field_simp [hx', hy']
  linear_combination (∏ j ∈ U, (y j - y m)) * h₂ - (∏ j ∈ U, (y j - z)) * h₁

-- The upper-coordinate version uses the transposed residual. Its new
-- column is discarded by the same pivot operation.
private lemma det_upper_step (k m : ι) (A B : Matrix ι ι K) (x y c : ι → K) (z : K)
    (hk : ∀ i, A k i = 1) (hk' : B k m = 1)
    (he : ∀ j i, i ≠ m → B j i = A j i)
    (ha : ∀ j ≠ k, ∀ i, (x i - y j) * A j i = c j)
    (hb : ∀ j ≠ k, (z - y j) * B j m = c j)
    (hx : ∀ i ≠ m, x m ≠ x i)
    (hy : ∀ j ≠ k, z ≠ y j) :
    B.det = A.det * (∏ i ∈ univ.erase m, (z - x i) / (x m - x i)) *
      (∏ j ∈ univ.erase k, (x m - y j) / (z - y j)) := by
  let X := Function.update x m z
  have hBk (i : ι) : B k i = 1 := by
    by_cases hi : i = m
    · exact hi.symm ▸ hk'
    · rw [he k i hi, hk]
  have hB (j : ι) (hj : j ≠ k) (i : ι) : (X i - y j) * B j i = c j := by
    by_cases him : i = m
    · subst i; simpa only [X, Function.update_self] using hb j hj
    · rw [he j i him]
      simpa only [X, Function.update_of_ne him] using ha j hj i
  let D (C : Matrix ι ι K) := Matrix.of fun i j =>
    if i = m then (if j = k then 1 else c j) else if j = k then 0 else C j i
  have hres : D B = D A := by
    ext i j
    by_cases hi : i = m <;> simp [D, hi, he]
  have h₁ := det_upper_factor k m A x y c hk ha
  have h₂ := det_upper_factor k m B X y c hBk hB
  change _ = _ * (D A).det at h₁
  change _ = _ * (D B).det at h₂
  have hX : (∏ i ∈ univ.erase m, (X m - X i)) = ∏ i ∈ univ.erase m, (z - x i) := by
    exact prod_congr rfl fun i hi => by simp [X, ne_of_mem_erase hi]
  rw [hres, hX, show X m = z from Function.update_self ..] at h₂
  rw [prod_div_distrib, prod_div_distrib]
  have hx' : (∏ i ∈ univ.erase m, (x m - x i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hx i (ne_of_mem_erase hi))
  have hy' : (∏ j ∈ univ.erase k, (z - y j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hy j (ne_of_mem_erase hj))
  field_simp [hx', hy']
  linear_combination (∏ i ∈ univ.erase m, (x m - x i)) * h₂ -
    (∏ i ∈ univ.erase m, (z - x i)) * h₁

end
end PathLaws.Macdonald
