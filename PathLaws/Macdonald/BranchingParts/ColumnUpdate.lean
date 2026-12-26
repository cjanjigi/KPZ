module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.BranchingParts.RowUpdate

/-! A free upper-coordinate increment in the determinant proof of
Borodin–Corwin `piereEqn`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

-- Within i ≤ j, the upper endpoints i.castSucc and j.succ are distinct.
-- Separate their contributions when one upper coordinate changes.
private lemma prod_upper_position {M : Type*} [CommMonoid M]
    (m : Fin (n + 1)) (L R : Fin n → M) :
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), (if j.succ = m then L i else 1) *
      (if i.castSucc = m then R j else 1)) =
      (∏ i ∈ univ.filter (fun i => i.castSucc < m), L i) *
        (∏ j ∈ univ.filter (fun j => m < j.succ), R j) := by
  classical
  simp only [prod_mul_distrib]
  congr 1
  · induction m using Fin.cases with
    | zero => simp
    | succ m =>
      have h (i : Fin n) : (∏ j ∈ univ.filter (i ≤ ·), if j.succ = m.succ then L i else 1) =
          if i ≤ m then L i else 1 := by
        simp only [Fin.succ_inj, prod_ite_eq', mem_filter, mem_univ, true_and]
      simp only [h, Fin.castSucc_lt_succ_iff, prod_filter]
  · induction m using Fin.lastCases with
    | last =>
      have h (j : Fin n) : ¬ Fin.last n < j.succ := not_lt_of_ge (Fin.le_last _)
      simp [Fin.castSucc_ne_last, h]
    | cast m =>
      have h (i : Fin n) : (∏ j ∈ univ.filter (i ≤ ·), if i.castSucc = m.castSucc then R j else 1) =
          if i = m then ∏ j ∈ univ.filter (m ≤ ·), R j else 1 := by
        by_cases hi : i = m
        · subst i; simp
        · simp [hi]
      simp only [h, Fin.castSucc_lt_succ_iff, prod_ite_eq', mem_univ, ite_true]

-- Apply the q-tail shift exactly at the two possible upper endpoints.
private lemma upper_horizontal_shift (F : K → K) (q t : K)
    (x : Fin (n + 1) → K) (y : Fin n → K) (m : Fin (n + 1))
    (hq : q ≠ 0) [DecidableEq K]
    (hleft : ∀ i j : Fin n, i ≤ j → j.succ = m →
      ∀ u ∈ ({x i.castSucc / (t * (q * x j.succ)), y i / (q * x j.succ)} : Finset K),
        F (q * u) = F u * shiftRatio q t u ∧ shiftRatio q t u ≠ 0)
    (hright : ∀ i j : Fin n, i ≤ j → i.castSucc = m →
      ∀ u ∈ ({x i.castSucc / (t * x j.succ), x i.castSucc / (t * y j)} : Finset K),
        F (q * u) = F u * shiftRatio q t u)
    :
    let x' := Function.update x m (q * x m)
    let L := fun i => shiftRatio q t (y i / (q * x m)) /
      shiftRatio q t (x i.castSucc / (t * (q * x m)))
    let R := fun j => shiftRatio q t (x m / (t * x j.succ)) / shiftRatio q t (x m / (t * y j))
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F t x' y i j) =
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F t x y i j) *
      ((∏ i ∈ univ.filter (fun i => i.castSucc < m), L i) *
        (∏ j ∈ univ.filter (fun j => m < j.succ), R j)) := by
  intro x' L R
  have he (i j : Fin n) (hij : i ≤ j) :
      horizontalFactor F t x' y i j = horizontalFactor F t x y i j *
        ((if j.succ = m then L i else 1) * (if i.castSucc = m then R j else 1)) := by
    have hlt : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
    by_cases hj : j.succ = m
    · have hi : i.castSucc ≠ m := hlt.ne.trans_eq hj
      have e₁ := hleft i j hij hj (x i.castSucc / (t * (q * x j.succ))) (by simp)
      have e₂ := hleft i j hij hj (y i / (q * x j.succ)) (by simp)
      simp only [hj] at e₁ e₂
      simp only [x', L, horizontalFactor, Function.update_of_ne hi, hj, Function.update_self,
        ite_eq_right hi, ite_true, mul_one]
      have hc (u v : K) : q * (u / (t * (q * v))) = u / (t * v) := by
        rw [mul_left_comm t, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq]
      have hc' (u v : K) : q * (u / (q * v)) = u / v := by
        rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq]
      rw [hc] at e₁
      rw [hc'] at e₂
      rw [e₁.1, e₂.1, div_mul_div_comm]
      symm
      convert mul_div_mul_right _ _ (mul_ne_zero e₁.2 e₂.2) using 1; ring
    · by_cases hi : i.castSucc = m
      · have e₁ := hright i j hij hi (x i.castSucc / (t * x j.succ)) (by simp)
        have e₂ := hright i j hij hi (x i.castSucc / (t * y j)) (by simp)
        simp only [hi] at e₁ e₂
        simp only [x', R, horizontalFactor, Function.update_of_ne hj, hi, Function.update_self,
          ite_eq_right hj, ite_true, one_mul]
        rw [mul_div_assoc q (x m) (t * x j.succ), mul_div_assoc q (x m) (t * y j), e₁, e₂]
        simp only [div_eq_mul_inv, _root_.mul_inv_rev]
        ring
      · simp [x', hi, hj, horizontalFactor]
  calc
    _ = ∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F t x y i j *
        ((if j.succ = m then L i else 1) * (if i.castSucc = m then R j else 1)) :=
      prod_congr rfl fun i _ => prod_congr rfl fun j hj => he i j (mem_filter.mp hj).2
    _ = _ := by rw [← prod_upper_position]; simp only [prod_mul_distrib]

private lemma macdonaldPsi_upper_increment (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu : Fin n → ℕ) (lam lam' : Fin (n + 1) → ℕ)
    (hm : Interlaces mu lam) (hm' : Interlaces mu lam') (hl : Antitone lam) (hl' : Antitone lam')
    (m : Fin (n + 1)) (hinc : lam' m = lam m + 1) (hfix : ∀ i ≠ m, lam' i = lam i) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let x := spectral Q T lam
    let y := spectral Q T mu
    let L := fun i => shiftRatio Q T (y i / (Q * x m)) /
      shiftRatio Q T (x i.castSucc / (T * (Q * x m)))
    let R := fun j => shiftRatio Q T (x m / (T * x j.succ)) / shiftRatio Q T (x m / (T * y j))
    macdonaldPsi q t mu lam' hm' = macdonaldPsi q t mu lam hm *
      ((∏ i ∈ univ.filter (fun i => i.castSucc < m), L i) *
        (∏ j ∈ univ.filter (fun j => m < j.succ), R j)) := by
  classical
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := spectral Q T lam
  let x' := spectral Q T lam'
  let y := spectral Q T mu
  have hQ : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have hm'₁ : x' m = Q * x m := by
    simp only [x', x, spectral, hinc, pow_succ', mul_assoc]
  have hfix' (i : Fin (n + 1)) (hi : i ≠ m) : x' i = x i := by simp [x, x', spectral, hfix i hi]
  have hu : x' = Function.update x m (Q * x m) := by
    funext i
    by_cases hi : i = m
    · subst i; simpa using hm'₁
    · simpa [hi] using hfix' i hi
  have hleft (i j : Fin n) (hij : i ≤ j) (hj : j.succ = m) :
      ‖x i.castSucc / (T * (Q * x j.succ))‖ ≤ 1 ∧ ‖y i / (Q * x j.succ)‖ ≤ 1 := by
    have hi : i.castSucc ≠ m := (Fin.castSucc_lt_succ_iff.mpr hij).ne.trans_eq hj
    obtain ⟨_, h₁, _, h₂⟩ := spectral_arguments Q T hQ hT mu lam' hm' hl' i j hij
    rw [hj] at h₁ h₂ ⊢
    change x' i.castSucc / (T * x' m) = _ at h₁
    change y i / x' m = _ at h₂
    rw [hfix' i.castSucc hi, hm'₁] at h₁
    rw [hm'₁] at h₂
    exact ⟨h₁ ▸ psi_arg_bound q t _ _, h₂ ▸ psi_arg_bound q t _ _⟩
  have hright (i j : Fin n) (hij : i ≤ j) :
      ‖x i.castSucc / (T * x j.succ)‖ ≤ 1 ∧ ‖x i.castSucc / (T * y j)‖ ≤ 1 := by
    obtain ⟨_, h₁, h₂, _⟩ := spectral_arguments Q T hQ hT mu lam hm hl i j hij
    exact ⟨h₁ ▸ psi_arg_bound q t _ _, h₂ ▸ psi_arg_bound q t _ _⟩
  dsimp only
  rw [spectral_psi q t ht mu lam' hm' hl', spectral_psi q t ht mu lam hm hl]
  change (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor (tailRatio q t) T x' y i j) = _
  rw [hu]
  refine upper_horizontal_shift (tailRatio q t) Q T x y m hQ ?_ ?_
  · intro i j hij hj u hh
    have hb : ‖u‖ ≤ 1 := by
      rcases mem_insert.mp hh with rfl | he
      · exact (hleft i j hij hj).1
      · rw [mem_singleton.mp he]
        exact (hleft i j hij hj).2
    exact ⟨tailRatio_mul_q q t hb, shiftRatio_ne q t hb⟩
  · intro i j hij _ u hh
    have hb : ‖u‖ ≤ 1 := by
      rcases mem_insert.mp hh with rfl | he
      · exact (hright i j hij).1
      · rw [mem_singleton.mp he]
        exact (hright i j hij).2
    exact tailRatio_mul_q q t hb

private def upperVerticalKernel (q t : K) (x : Fin (n + 1) → K) (i j : Fin (n + 1)) : K :=
  shiftRatio q t (x i / (t * (q * x j))) / shiftRatio q t (x i / (q * x j))

private lemma sub_div_centre (a x y : K) (ha : a ≠ 0) :
    x / a - y = (x - a * y) / a := by
  rw [sub_div, mul_div_cancel_left₀ _ ha]

private lemma col_pivot_marked (a x w : K) (ha : a ≠ 0) :
    (x / a - w / a) / (x - w / a) = (x - w) / (a * x - w) := by
  rw [← sub_div]
  have h : x - w / a = (a * x - w) / a := by rw [sub_div, mul_div_cancel_left₀ _ ha]
  rw [h, div_div_div_cancel_right₀ ha]

private lemma shiftRatio_qden (q t u v : K) (hq : q ≠ 0) (hv : v ≠ 0) :
    shiftRatio q t (u / (q * v)) = (v - u) / (v - (t / q) * u) := by
  rw [div_mul_eq_div_div, shiftRatio_qmul q t u v hq hv]

-- The vertical factor newly created by the upper mark cancels the
-- appropriate horizontal denominator at its left endpoint.
private lemma upper_left_pair (q t x w : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0)
    (h : b = false → shiftRatio q t (w / (t * (q * x))) ≠ 0) :
    let a := t / q
    let v := if b then q * w else w
    let z := if b then w / a else w
    (shiftRatio q t (v / (t * (q * x))))⁻¹ *
      (if b then 1 else shiftRatio q t (w / (t * (q * x))) / shiftRatio q t (w / (q * x))) =
      a * ((x / a - z) / (x - z)) := by
  dsimp only
  have ha := div_ne_zero ht hq
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [← mul_div_assoc, inv_mul_cancel₀ (h rfl), one_div, shiftRatio_qden q t w x hq hx, inv_div,
      sub_div_centre _ _ _ ha, ← mul_div_assoc, mul_div_cancel₀ _ ha]
  · simp only [ite_true, mul_one]
    have e : (q * w) / (t * (q * x)) = w / (t * x) := by
      rw [mul_left_comm t, mul_div_mul_left _ _ hq]
    rw [e, lower_upper_left q t w x hq ht hx, col_pivot_marked _ _ _ ha]
    have e₁ : w - x = -(x - w) := by ring
    have e₂ : w - t / q * x = -(t / q * x - w) := by ring
    rw [e₁, e₂, neg_div_neg_eq]

-- The removed vertical factor at the right endpoint leaves precisely
-- the ratio in the upper-coordinate pivot formula.
private lemma upper_right_pair (q t x w : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0)
    (h : b = true → shiftRatio q t (x / (t * (q * w))) ≠ 0) :
    let a := t / q
    let v := if b then q * w else w
    let z := if b then w / a else w
    shiftRatio q t (x / (t * v)) *
      (if b then (shiftRatio q t (x / (t * (q * w))) / shiftRatio q t (x / (q * w)))⁻¹ else 1) =
      (x / a - z) / (x - z) := by
  dsimp only
  have ha := div_ne_zero ht hq
  cases b
  · simp only [Bool.false_eq_true, ite_false, mul_one]
    rw [shiftRatio_tmul q t x w hq ht hw, sub_div_centre _ _ _ ha, ← div_mul_eq_div_div]
    have e₁ : t / q * w - x = -(x - t / q * w) := by ring
    have e₂ : t / q * (w - x) = -((x - w) * (t / q)) := by ring
    rw [e₁, e₂, neg_div_neg_eq, mul_comm (x - w)]
  · simp only [ite_true, inv_div]
    rw [mul_div_cancel₀ _ (h rfl), shiftRatio_qden q t x w hq hw, col_pivot_marked _ _ _ ha]
    have e₁ : w - x = -(x - w) := by ring
    have e₂ : w - t / q * x = -(t / q * x - w) := by ring
    rw [e₁, e₂, neg_div_neg_eq]

private lemma upper_y_left (q t x y : K) (hq : q ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) :
    let a := t / q
    shiftRatio q t (y / (q * x)) = ((x - y) / (x / a - y)) / a := by
  dsimp only
  have ha := div_ne_zero ht hq
  rw [shiftRatio_qden q t y x hq hx, sub_div_centre _ _ _ ha, ← div_mul_eq_div_div, div_mul_cancel₀ _ ha]

private lemma upper_y_right (q t x y : K) (hq : q ≠ 0) (ht : t ≠ 0) (hy : y ≠ 0) :
    let a := t / q
    (shiftRatio q t (x / (t * y)))⁻¹ = (x - y) / (x / a - y) := by
  dsimp only
  rw [lower_upper_left q t x y hq ht hy, sub_div_centre _ _ _ (div_ne_zero ht hq),
    div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

private lemma product_left_castSucc {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) (m : Fin (n + 1)) :
    ∏ i ∈ univ.filter (· < m), f i = ∏ i ∈ univ.filter (fun i : Fin n => i.castSucc < m), f i.castSucc := by
  simp only [prod_filter, Fin.prod_univ_castSucc (n := n), not_lt_of_ge (Fin.le_last m), ite_false, mul_one]

private lemma product_right_succ {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) (m : Fin (n + 1)) :
    ∏ i ∈ univ.filter (m < ·), f i = ∏ i ∈ univ.filter (fun i : Fin n => m < i.succ), f i.succ := by
  simp only [prod_filter, Fin.prod_univ_succ (n := n), not_lt_of_ge (Fin.zero_le m), ite_false, one_mul]

private lemma upper_mixed_product (q t : K) (x : Fin (n + 1) → K) (y : Fin n → K)
    (m : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (hq : q ≠ 0) (ht : t ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hL : ∀ i < m, i ∉ S → shiftRatio q t (x i / (t * (q * x m))) ≠ 0)
    (hR : ∀ j > m, j ∈ S → shiftRatio q t (x m / (t * (q * x j))) ≠ 0) :
    let a := t / q
    let v := fun i => if i ∈ S then q * x i else x i
    let z := fun i => if i ∈ S then x i / a else x i
    let L := fun i => shiftRatio q t (y i / (q * x m)) /
      shiftRatio q t (v i.castSucc / (t * (q * x m)))
    let R := fun j => shiftRatio q t (x m / (t * v j.succ)) / shiftRatio q t (x m / (t * y j))
    (∏ i ∈ univ.filter (fun i => i.castSucc < m), L i) *
      (∏ j ∈ univ.filter (fun j => m < j.succ), R j) *
      (∏ i ∈ univ.filter (· < m), if i ∈ S then 1 else upperVerticalKernel q t x i m) *
      (∏ j ∈ univ.filter (m < ·), if j ∈ S then (upperVerticalKernel q t x m j)⁻¹ else 1) =
      (∏ j ∈ univ.erase m, (x m / a - z j) / (x m - z j)) *
        (∏ i, (x m - y i) / (x m / a - y i)) := by
  intro a v z L R
  let U := univ.filter (fun i : Fin n => i.castSucc < m)
  let V := univ.filter (fun j : Fin n => m < j.succ)
  let f := fun i => (x m - y i) / (x m / a - y i)
  let g := fun j => (x m / a - z j) / (x m - z j)
  let l := fun i => if i ∈ S then 1 else upperVerticalKernel q t x i m
  let r := fun j => if j ∈ S then (upperVerticalKernel q t x m j)⁻¹ else 1
  have hleft : (∏ i ∈ U, L i * l i.castSucc) = ∏ i ∈ U, g i.castSucc * f i := by
    apply prod_congr rfl
    intro i hi
    have e := upper_left_pair q t (x m) (x i.castSucc) (decide (i.castSucc ∈ S)) hq ht (hx m)
      (fun h => hL i.castSucc (mem_filter.mp hi).2 (by simpa using h))
    have e' := upper_y_left q t (x m) (y i) hq ht (hx m)
    change shiftRatio q t (y i / (q * x m)) /
      shiftRatio q t (v i.castSucc / (t * (q * x m))) * l i.castSucc = _
    rw [div_eq_mul_inv, mul_assoc]
    erw [show (shiftRatio q t (v i.castSucc / (t * (q * x m))))⁻¹ * l i.castSucc = a * g i.castSucc
      by simpa only [v, l, g, z, a, decide_eq_true_eq, upperVerticalKernel] using e]
    rw [show shiftRatio q t (y i / (q * x m)) = f i / a from e', ← mul_assoc, div_mul_cancel₀ _ (div_ne_zero ht hq), mul_comm]
  have hright : (∏ j ∈ V, R j * r j.succ) = ∏ j ∈ V, g j.succ * f j := by
    apply prod_congr rfl
    intro j hj
    have e := upper_right_pair q t (x m) (x j.succ) (decide (j.succ ∈ S)) hq ht (hx j.succ)
      (fun h => hR j.succ (mem_filter.mp hj).2 (by simpa using h))
    have e' := upper_y_right q t (x m) (y j) hq ht (hy j)
    change shiftRatio q t (x m / (t * v j.succ)) / shiftRatio q t (x m / (t * y j)) * r j.succ = _
    rw [div_eq_mul_inv, mul_right_comm,
      show shiftRatio q t (x m / (t * v j.succ)) * r j.succ = g j.succ
        by simpa only [v, r, g, z, a, decide_eq_true_eq, upperVerticalKernel] using e]
    exact congrArg (g j.succ * ·) e'
  have hf : (∏ i ∈ U, f i) * (∏ j ∈ V, f j) = ∏ i, f i := by
    have he : V = univ.filter (fun i : Fin n => ¬ i.castSucc < m) := by
      ext i
      simp [V, not_lt, Fin.le_castSucc_iff]
    rw [he, prod_filter_mul_prod_filter_not]
  have hg : (∏ i ∈ U, g i.castSucc) * (∏ j ∈ V, g j.succ) = ∏ i ∈ univ.erase m, g i := by
    rw [← product_left_castSucc, ← product_right_succ]
    exact prod_erase_cut g m
  change (∏ i ∈ U, L i) * (∏ j ∈ V, R j) * (∏ i ∈ univ.filter (· < m), l i) *
    (∏ j ∈ univ.filter (m < ·), r j) = (∏ j ∈ univ.erase m, g j) * (∏ i, f i)
  rw [product_left_castSucc, product_right_succ]
  calc
    _ = (∏ i ∈ U, L i * l i.castSucc) * (∏ j ∈ V, R j * r j.succ) := by
      rw [prod_mul_distrib, prod_mul_distrib]
      dsimp only [U, V]
      ac_rfl
    _ = ((∏ i ∈ U, g i.castSucc) * (∏ j ∈ V, g j.succ)) *
        ((∏ i ∈ U, f i) * (∏ j ∈ V, f j)) := by
      rw [hleft, hright, prod_mul_distrib, prod_mul_distrib]
      ac_rfl
    _ = _ := by rw [hg, hf]

private def incrementParts (lam : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  lam i + if i ∈ S then 1 else 0

private def selectedX (a : K) (x : Fin (n + 1) → K)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : K :=
  if i ∈ S then x i / a else x i

private lemma spectral_increment (q t : K) (lam : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    spectral q t (incrementParts lam S) i =
      if i ∈ S then q * spectral q t lam i else spectral q t lam i := by
  by_cases hi : i ∈ S <;> simp [spectral, incrementParts, hi, pow_succ', mul_assoc]

private def columnStripWeight (q : QParameter) (t : TParameter) (nu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) (h : Interlaces nu (incrementParts lam S)) : ℂ :=
  macdonaldPsi q t nu (incrementParts lam S) h *
    ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      verticalTerm (upperVerticalKernel (q.1 : ℂ) (t.1 : ℂ) (spectral (q.1 : ℂ) (t.1 : ℂ) lam)) S i j

private lemma columnStripWeight_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (m : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hm : m ∉ S)
    (h : Interlaces nu (incrementParts lam S)) (h' : Interlaces nu (incrementParts lam (insert m S)))
    (hl : Antitone (incrementParts lam S)) (hl' : Antitone (incrementParts lam (insert m S))) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let z := selectedX a x S
    columnStripWeight q t nu lam (insert m S) h' = columnStripWeight q t nu lam S h *
      ((∏ j ∈ univ.erase m, (x m / a - z j) / (x m - z j)) *
        (∏ i, (x m - y i) / (x m / a - y i))) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := spectral Q T lam
  let y := spectral Q T nu
  have hQ : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have hinc : incrementParts lam (insert m S) m = incrementParts lam S m + 1 := by
    simp [incrementParts, hm]
  have hfix (i : Fin (n + 1)) (hi : i ≠ m) :
      incrementParts lam (insert m S) i = incrementParts lam S i := by
    simp [incrementParts, hi]
  -- Change the horizontal factors touching the newly incremented upper part.
  have hPsi := macdonaldPsi_upper_increment q t ht nu _ _ h h' hl hl' m hinc hfix
  dsimp only at hPsi
  simp only [spectral_increment (q.1 : ℂ) (t.1 : ℂ) lam S, hm, ite_false] at hPsi
  -- Bound the two endpoint ratios using the shapes after and before insertion.
  have hL (i : Fin (n + 1)) (hi : i < m) (hi' : i ∉ S) :
      shiftRatio Q T (x i / (T * (Q * x m))) ≠ 0 := by
    have hb : 1 ≤ m.val - i.val := by omega
    have hn := spectral_div_tpow_norm q t ht _ hl' i m hi.le 1 hb
    simp only [pow_one, spectral_increment] at hn
    rw [ite_eq_right (fun e => (mem_insert.mp e).elim hi.ne hi'), ite_eq_left (mem_insert_self ..)] at hn
    exact shiftRatio_ne q t hn
  have hR (j : Fin (n + 1)) (hj : m < j) (hj' : j ∈ S) :
      shiftRatio Q T (x m / (T * (Q * x j))) ≠ 0 := by
    have hb : 1 ≤ j.val - m.val := by omega
    have hn := spectral_div_tpow_norm q t ht _ hl m j hj.le 1 hb
    simp only [pow_one, spectral_increment, hm, hj', ite_false, ite_true] at hn
    exact shiftRatio_ne q t hn
  have hV (j : Fin (n + 1)) (hj : m < j) (hj' : j ∈ S) :
      upperVerticalKernel Q T x m j ≠ 0 := by
    have hn := spectral_div_tpow_norm q t ht _ hl m j hj.le 0 (Nat.zero_le _)
    simp only [pow_zero, one_mul, spectral_increment, hm, hj', ite_false, ite_true] at hn
    exact div_ne_zero (hR j hj hj') (shiftRatio_ne q t hn)
  have hVert := prod_vertical_insert (upperVerticalKernel Q T x) S m hm hV
  have hx (i : Fin (n + 1)) : x i ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hT)
  have hy (i : Fin n) : y i ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hT)
  -- Combine these ratios with the vertical product to obtain the column pivot.
  have hMix := upper_mixed_product Q T x y m S hQ hT hx hy hL hR
  dsimp only at hMix ⊢
  unfold columnStripWeight
  change macdonaldPsi q t _ _ h' * _ = macdonaldPsi q t _ _ h * _ * _
  rw [hPsi, hVert]
  simp only [selectedX]
  dsimp only [x, y, Q, T] at hMix
  rw [← hMix]
  dsimp only [x, y, Q, T]
  ring

private lemma selectedX_insert (a : K) (x : Fin (n + 1) → K) (S : Finset (Fin (n + 1))) (m : Fin (n + 1)) :
    selectedX a x (insert m S) = Function.update (selectedX a x S) m (x m / a) := by
  funext i
  by_cases hi : i = m
  · subst i; simp [selectedX]
  · simp [selectedX, hi]

private lemma columnWeight_matches_det_on_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (m : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hm : m ∉ S)
    (h : Interlaces nu (incrementParts lam S)) (h' : Interlaces nu (incrementParts lam (insert m S)))
    (hl : Antitone (incrementParts lam S)) (hl' : Antitone (incrementParts lam (insert m S)))
    (p : Fin n → Option (Fin (n + 1) × ℂ))
    (hf : ∀ j i c, p j = some (i, c) → i ≠ m)
    (a : ℂ) (ha : a = (t.1 : ℂ) / (q.1 : ℂ))
    (x : Fin (n + 1) → ℂ) (hx : x = spectral (q.1 : ℂ) (t.1 : ℂ) lam)
    (y : Fin n → ℂ) (hy : y = spectral (q.1 : ℂ) (t.1 : ℂ) nu)
    (hc : ∀ j, admissibleRow (selectedX a x S) (y j) (p j))
    (hx' : ∀ i ≠ m, x m ≠ selectedX a x S i)
    (hy' : ∀ j, x m / a ≠ y j) :
    let D := fun U : Finset (Fin (n + 1)) => (borderedCauchy (selectedX a x U) y p).det
    columnStripWeight q t nu lam (insert m S) h' * D S =
      columnStripWeight q t nu lam S h * D (insert m S) := by
  have hW := columnStripWeight_insert q t ht nu lam m S hm h h' hl hl'
  simp only [← ha, ← hx, ← hy] at hW
  have hz : selectedX a x S m = x m := by simp [selectedX, hm]
  have hD := borderedCauchy_upper_update (selectedX a x S) y p m (x m / a) hc hf
    (by simpa only [hz] using hx') hy'
  rw [← selectedX_insert, hz] at hD
  dsimp only at hW ⊢
  rw [hW, hD]
  ac_rfl

end
end PathLaws.Macdonald
