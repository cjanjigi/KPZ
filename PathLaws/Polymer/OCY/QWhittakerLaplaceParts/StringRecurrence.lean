module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Whittaker.CauchyAlgebra
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift

@[expose] public section

section
open Finset Polynomial

noncomputable section

/-- The finite residue sum in Borodin–Corwin `mukprop`, evaluated by
interpolating the difference of the two monic numerator polynomials. -/
theorem string_residue_sum (k : ℕ) (b y : Fin k → ℂ)
    (hb : Function.Injective b) (h0 : ∀ i, b i ≠ 0) :
    (∑ i, ((∏ j, (b i - y j)) / (∏ j ∈ univ.erase i, (b i - b j))) / b i) =
      1 - ∏ i, y i / b i := by
  let P := Lagrange.nodal univ y
  let B := Lagrange.nodal univ b
  have hd : (P - B).degree < (#(univ : Finset (Fin k)) : WithBot ℕ) := by
    have hp : P.degree = (#(univ : Finset (Fin k)) : WithBot ℕ) := Lagrange.degree_nodal
    have hm : P.Monic := Lagrange.nodal_monic
    have hB : B.Monic := Lagrange.nodal_monic
    rw [← hp]
    exact degree_sub_lt_left (hp.trans Lagrange.degree_nodal.symm) hm.ne_zero
      (hm.leadingCoeff.trans hB.leadingCoeff.symm)
  -- Both polynomials are monic of the same degree, so their difference interpolates
  -- the numerator's values at the poles of the quotient.
  have hpoly : P - B = Lagrange.interpolate univ b (fun i => P.eval (b i)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hb.injOn hd fun i hi => by
      rw [eval_sub, show B.eval (b i) = 0 from Lagrange.eval_nodal_at_node hi, sub_zero]
  have hzero := congrArg (eval (0 : ℂ)) hpoly
  have hbar := Lagrange.eval_interpolate_not_at_node (s := univ) (v := b)
    (x := (0 : ℂ)) (fun i => P.eval (b i)) (fun i _ => (h0 i).symm)
  rw [eval_sub, hbar] at hzero
  change P.eval 0 - B.eval 0 = B.eval 0 * _ at hzero
  let S := ∑ i, ((∏ j, (b i - y j)) / (∏ j ∈ univ.erase i, (b i - b j))) / b i
  have hS : (∑ i, Lagrange.nodalWeight univ b i * (0 - b i)⁻¹ * P.eval (b i)) = -S := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [P, Lagrange.eval_nodal, Lagrange.nodalWeight, ← Finset.prod_inv_distrib,
      zero_sub, inv_neg, div_eq_mul_inv]
    ring
  rw [hS] at hzero
  have hB0 : B.eval 0 ≠ 0 := Lagrange.eval_nodal_not_at_node fun i _ => (h0 i).symm
  have hratio : P.eval 0 / B.eval 0 = ∏ i, y i / b i := by
    simp only [P, B, Lagrange.eval_nodal, ← Finset.prod_div_distrib, zero_sub, neg_div_neg_eq]
  change S = _
  rw [← hratio, ← div_self hB0, ← sub_div]
  apply (eq_div_iff hB0).mpr
  calc
    S * B.eval 0 = B.eval 0 - P.eval 0 := by linear_combination hzero
    _ = _ := by field_simp

end
end

section
open Filter Finset Function Set
open scoped BigOperators Topology

noncomputable section

private def cauchyVandermonde {n : ℕ} (b : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ l ∈ univ.filter (i < ·), (b l - b i)

-- The factors affected by a single coordinate are the pairs incident to it.
private theorem vandermonde_update {n : ℕ} (b : Fin n → ℂ) (hb : Injective b)
    (j : Fin n) (w : ℂ) :
    cauchyVandermonde (update b j w) =
      cauchyVandermonde b * ∏ i ∈ univ.erase j, (w - b i) / (b j - b i) := by
  let r := fun i => (w - b i) / (b j - b i)
  let S := fun i l => if i = j then r l else if l = j then r i else 1
  have he (i l : Fin n) (hil : i < l) :
      update b j w l - update b j w i = (b l - b i) * S i l := by
    by_cases hi : i = j
    · subst i
      have hlj := hil.ne.symm
      simp only [S, update_self, update_of_ne hlj, ite_eq_left rfl, r]
      rw [← neg_sub (b l) (b j), div_neg, mul_neg, mul_div_cancel₀ _ (sub_ne_zero.mpr (hb.ne hil.ne.symm)),
        neg_sub]
    · by_cases hl : l = j
      · subst l
        simp only [S, update_self, update_of_ne hi, ite_eq_right hi, r]
        exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (hb.ne (Ne.symm hi)))).symm
      · simp only [S, update_of_ne hi, update_of_ne hl, ite_eq_right hi, ite_eq_right hl, mul_one]
  have hprod : (∏ i, ∏ l ∈ univ.filter (i < ·), S i l) =
      ∏ i ∈ univ.erase j, r i := by
    rw [← prod_erase_mul _ _ (mem_univ j)]
    have hj : (∏ l ∈ univ.filter (j < ·), S j l) = ∏ l ∈ univ.filter (j < ·), r l := by
      simp only [S, ite_eq_left rfl]
    have ho (i : Fin n) (hi : i ∈ univ.erase j) :
        (∏ l ∈ univ.filter (i < ·), S i l) = if i < j then r i else 1 := by
      by_cases hij : i < j
      · rw [ite_eq_left hij, prod_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _, hij⟩)]
        · simp [S, ne_of_mem_erase hi]
        · intro l _ hlj
          simp [S, ne_of_mem_erase hi, hlj]
      · rw [ite_eq_right hij, prod_eq_one]
        intro l hl
        have hlj : l ≠ j := fun h => hij (h ▸ (mem_filter.mp hl).2)
        simp [S, ne_of_mem_erase hi, hlj]
    rw [hj, prod_congr rfl ho, ← prod_filter]
    have habove : (univ.erase j).filter (fun i => ¬ i < j) = univ.filter (j < ·) := by
      ext i
      simp only [mem_filter, mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm, fun h => ⟨h.ne.symm, h.not_gt⟩⟩
    rw [← habove, prod_filter_mul_prod_filter_not]
  unfold cauchyVandermonde
  calc
    _ = ∏ i, ∏ l ∈ univ.filter (i < ·), (b l - b i) * S i l :=
      prod_congr rfl fun i _ => prod_congr rfl fun l hl => he i l (mem_filter.mp hl).2
    _ = _ := by simp only [prod_mul_distrib, hprod, r]

private def stringCauchy {ι : Type*} (y b : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i l => (y i - b l)⁻¹

private theorem det_stringCauchy {n : ℕ} (y b : Fin n → ℂ) (hsep : ∀ i l, y i ≠ b l) :
    (stringCauchy y b).det = cauchyVandermonde y * cauchyVandermonde (-b) /
      ∏ l, ∏ i, (y i - b l) := by
  have hd := PathLaws.Whittaker.det_cauchy_add y (-b) (fun i l => by
    simpa only [Pi.neg_apply, ← sub_eq_add_neg] using sub_ne_zero.mpr (hsep i l))
  rw [Finset.prod_comm]
  simpa only [stringCauchy, cauchyVandermonde, Pi.neg_apply, ← sub_eq_add_neg] using hd

private def normalizedStringColumn {ι : Type*} [DecidableEq ι] (y : ι → ℂ) (j : ι) (u : ℂ) (i : ι) : ℂ :=
  if i = j then 1 else (y j - u) / (y i - u)

-- This formula also applies when u is the j-th string endpoint. The normalized
-- column then becomes the j-th coordinate vector, as required for a singleton.
private theorem det_normalizedStringColumn {n : ℕ} (y b : Fin n → ℂ) (hb : Injective b)
    (hsep : ∀ i l, y i ≠ b l) (j : Fin n) (u : ℂ) (hu : ∀ i, i ≠ j → y i ≠ u) :
    ((stringCauchy y b).updateCol j (normalizedStringColumn y j u)).det =
      (stringCauchy y b).det *
        (∏ l ∈ univ.erase j, (u - b l) / (b j - b l)) *
        ((∏ i, (y i - b j)) / ∏ i ∈ univ.erase j, (y i - u)) := by
  let V := fun w => (∏ l ∈ univ.erase j, (w - b l) / (b j - b l))
  let D := fun w => (∏ i ∈ univ.erase j, (y i - w))
  let F := fun w => ((stringCauchy y b).updateCol j (normalizedStringColumn y j w)).det
  let G := fun w => (stringCauchy y b).det * V w * ((∏ i, (y i - b j)) / D w)
  have he (w : ℂ) (hw : ∀ i, y i ≠ w) : F w = G w := by
    have hc : (stringCauchy y b).updateCol j (normalizedStringColumn y j w) =
        (stringCauchy y b).updateCol j ((y j - w) • fun i => (y i - w)⁻¹) := by
      congr 1
      funext i
      by_cases hi : i = j
      · subst i
        simp only [normalizedStringColumn, ite_true, Pi.smul_apply, smul_eq_mul,
          mul_inv_cancel₀ (sub_ne_zero.mpr (hw _))]
      · simp only [normalizedStringColumn, ite_eq_right hi, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    have hcol : (stringCauchy y b).updateCol j (fun i => (y i - w)⁻¹) =
        stringCauchy y (update b j w) := by
      ext i l
      by_cases hl : l = j
      · subst l
        simp only [Matrix.updateCol_self, stringCauchy, Matrix.of_apply, Function.update_self]
      · simp only [Matrix.updateCol_ne hl, stringCauchy, Matrix.of_apply, Function.update_of_ne hl]
    have hsep' (i l) : y i ≠ update b j w l := by
      by_cases hl : l = j
      · subst l
        simpa only [Function.update_self] using hw i
      · simpa only [Function.update_of_ne hl] using hsep i l
    have hneg : -(update b j w) = update (-b) j (-w) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    have hv : cauchyVandermonde (-(update b j w)) = cauchyVandermonde (-b) * V w := by
      rw [hneg, vandermonde_update (-b) (fun _ _ h => hb (neg_injective h)) j (-w)]
      dsimp only [V, Pi.neg_apply]
      congr 1
      apply Finset.prod_congr rfl
      intro l _
      rw [neg_sub_neg, neg_sub_neg, ← neg_sub w (b l), ← neg_sub (b j) (b l), neg_div_neg_eq]
    let E := ∏ l ∈ univ.erase j, ∏ i, (y i - b l)
    have hD (w) (hw : ∀ i, i ≠ j → y i ≠ w) : D w ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hw i (ne_of_mem_erase hi))
    have hd : (∏ l, ∏ i, (y i - b l)) = E * ∏ i, (y i - b j) :=
      (prod_erase_mul _ _ (mem_univ j)).symm
    have hd' : (∏ l, ∏ i, (y i - update b j w l)) = E * (D w * (y j - w)) := by
      rw [← prod_erase_mul _ _ (mem_univ j), Function.update_self, ← prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
    have hbD : (∏ i, (y i - b j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hsep i j)
    have hE : E ≠ 0 :=
      prod_ne_zero_iff.mpr fun l _ => prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hsep i l)
    dsimp only [F, G]
    rw [hc, Matrix.det_updateCol_smul, hcol, det_stringCauchy _ _ hsep', det_stringCauchy _ _ hsep, hv, hd', hd]
    field_simp [sub_ne_zero.mpr (hw j), hD w (fun i _ => hw i), hbD, hE]
  -- Take the limit of the Cauchy formula with the selected column scaled
  -- before taking that limit, so the case of a string of length one is included.
  have hFc : ContinuousAt F u := by
    apply (continuous_id.matrix_det).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro l
    change ContinuousAt (fun w => ((stringCauchy y b).updateCol j (normalizedStringColumn y j w)) i l) u
    by_cases hl : l = j
    · subst l
      simp only [Matrix.updateCol_self, normalizedStringColumn]
      by_cases hi : i = j
      · simp only [hi, ite_true]; exact continuousAt_const
      · simp only [ite_eq_right hi]
        exact (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.mpr (hu i hi))
    · simp only [Matrix.updateCol_ne hl]
      exact continuousAt_const
  have hDc : ContinuousAt D u :=
    tendsto_finsetProd _ fun _ _ => continuousAt_const.sub continuousAt_id
  have hGc : ContinuousAt G u := by
    refine (continuousAt_const.mul (tendsto_finsetProd _ fun _ _ =>
      (continuousAt_id.sub continuousAt_const).div_const _)).mul (continuousAt_const.div hDc ?_)
    exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hu i (ne_of_mem_erase hi))
  have ha : ∀ᶠ w in 𝓝[≠] u, ∀ i, y i ≠ w := by
    apply eventually_all.mpr
    intro i
    by_cases hi : y i = u
    · rw [hi]
      have hn : ∀ᶠ w in 𝓝[≠] u, w ∈ ({u}ᶜ : Set ℂ) := self_mem_nhdsWithin
      exact hn.mono fun w hw => (show w ≠ u from hw).symm
    · exact (IsOpen.eventually_mem isOpen_compl_singleton (show u ∈ {y i}ᶜ from Ne.symm hi)).filter_mono
        nhdsWithin_le_nhds |>.mono fun w hw => (show w ≠ y i from hw).symm
  exact tendsto_nhds_unique_of_eventuallyEq hFc.continuousWithinAt hGc.continuousWithinAt
    (ha.mono he)

-- Cancel the factors belonging to the shifted column before summing.
private theorem normalized_string_weight {n : ℕ} (y b : Fin n → ℂ) (hb : Injective b)
    (hsep : ∀ i l, y i ≠ b l) (j : Fin n) (u : ℂ)
    (hu : ∀ i, i ≠ j → y i ≠ u) (hub : ∀ i, i ≠ j → u ≠ b i) :
    (-(1 / b j) * ∏ l ∈ univ.erase j, (u - y l) / (u - b l)) *
      ((stringCauchy y b).updateCol j (normalizedStringColumn y j u)).det =
        (stringCauchy y b).det *
          (((∏ l, (b j - y l)) / ∏ l ∈ univ.erase j, (b j - b l)) / b j) := by
  rw [det_normalizedStringColumn y b hb hsep j u hu]
  let s := univ.erase j
  have hcancel :
      (∏ l ∈ s, (u - y l) / (u - b l)) * (∏ l ∈ s, (u - b l) / (b j - b l)) =
        ∏ l ∈ s, (u - y l) / (b j - b l) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i hi => div_mul_div_cancel₀ (sub_ne_zero.mpr (hub i (ne_of_mem_erase hi)))
  have hpair :
      (∏ l ∈ s, (u - y l) / (b j - b l)) * (∏ l ∈ s, (y l - b j)) =
        (∏ l ∈ s, (y l - u)) * (∏ l ∈ s, (b j - y l) / (b j - b l)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← neg_sub (y i) u, ← neg_sub (b j) (y i), neg_div, neg_mul_neg]
    ring
  --]
  have hD : (∏ l ∈ s, (y l - u)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hu i (ne_of_mem_erase hi))
  have hy : (∏ l, (y l - b j)) = (∏ l ∈ s, (y l - b j)) * (y j - b j) :=
    (prod_erase_mul _ _ (mem_univ j)).symm
  have hb' : (∏ l, (b j - y l)) = (∏ l ∈ s, (b j - y l)) * (b j - y j) :=
    (prod_erase_mul _ _ (mem_univ j)).symm
  change (-(1 / b j) * (∏ l ∈ s, (u - y l) / (u - b l))) *
      ((stringCauchy y b).det *
        (∏ l ∈ s, (u - b l) / (b j - b l)) *
        ((∏ i, (y i - b j)) / ∏ i ∈ s, (y i - u))) = _
  rw [hy, hb']
  calc
    _ = (stringCauchy y b).det * ((-(1 / b j)) * (y j - b j)) *
        (((∏ l ∈ s, (u - y l) / (u - b l)) * (∏ l ∈ s, (u - b l) / (b j - b l))) *
          (∏ l ∈ s, (y l - b j)) / (∏ l ∈ s, (y l - u))) := by ring
    _ = _ := by
      rw [hcancel, hpair, mul_div_cancel_left₀ _ hD, prod_div_distrib]
      ring

/-- The singleton case in the recurrence of Borodin–Corwin `mukprop`
deletes the row and column of the base pole. -/
private theorem det_normalizedStringColumn_at_endpoint {n : ℕ} (y b : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) :
    ((stringCauchy y b).updateCol j (normalizedStringColumn y j (y j))).det =
      (stringCauchy (y ∘ j.succAbove) (b ∘ j.succAbove)).det := by
  let M := (stringCauchy y b).updateCol j (normalizedStringColumn y j (y j))
  change M.det = _
  rw [Matrix.det_succ_column _ j, Finset.sum_eq_single j]
  · have he : M j j = 1 := by simp [M, normalizedStringColumn]
    rw [he, mul_one]
    have hn : (-1 : ℂ) ^ (j.val + j.val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hn, one_mul]
    congr 1
    ext i l
    exact Matrix.updateCol_ne (Fin.succAbove_ne j l)
  · intro i _ hij
    simp only [M, Matrix.updateCol_self, normalizedStringColumn, ite_eq_right hij, sub_self, zero_div, mul_zero, zero_mul]
  · simp

end
end

section
open Finset Function
open scoped BigOperators

noncomputable section

private def stringLengths {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => range (k + 1)).filter fun lam => ∑ i, lam i = k

private theorem mem_stringLengths {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {lam : ι → ℕ} :
    lam ∈ stringLengths k ↔ ∑ i, lam i = k := by
  classical
  simp only [stringLengths, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun h i => h ▸ single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (mem_univ i)

private def increaseString {ι : Type*} [DecidableEq ι] (j : ι) (lam : ι → ℕ) : ι → ℕ :=
  update lam j (lam j + 1)

private def decreaseString {ι : Type*} [DecidableEq ι] (j : ι) (lam : ι → ℕ) : ι → ℕ :=
  update lam j (lam j - 1)

private theorem sum_increaseString {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (lam : ι → ℕ) :
    ∑ i, increaseString j lam i = (∑ i, lam i) + 1 := by
  rw [increaseString, sum_update_of_mem (mem_univ j), ← sum_erase_add _ _ (mem_univ j),
    sdiff_singleton_eq_erase]
  omega

private theorem sum_decreaseString {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (lam : ι → ℕ)
    (hj : 0 < lam j) : ∑ i, decreaseString j lam i = (∑ i, lam i) - 1 := by
  rw [decreaseString, sum_update_of_mem (mem_univ j), ← sum_erase_add _ _ (mem_univ j),
    sdiff_singleton_eq_erase]
  omega

private theorem decrease_increaseString {ι : Type*} [DecidableEq ι] (j : ι) (lam : ι → ℕ) :
    decreaseString j (increaseString j lam) = lam := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [decreaseString, increaseString, update_self, Nat.add_sub_cancel]
  · simp only [decreaseString, increaseString, update_of_ne h]

private theorem increase_decreaseString {ι : Type*} [DecidableEq ι] (j : ι) (lam : ι → ℕ)
    (hj : 0 < lam j) : increaseString j (decreaseString j lam) = lam := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [decreaseString, increaseString, update_self, Nat.sub_add_cancel hj]
  · simp only [decreaseString, increaseString, update_of_ne h]

private def orderedLengths (m k : ℕ) : Finset (Fin m → ℕ) :=
  (stringLengths k).filter (fun lam => ∀ i, 0 < lam i)

end
end

section
open Finset Function KPZErgodicity.GridTail

noncomputable section

-- Negating and exchanging the alphabets transposes the Cauchy matrix.
private theorem vCauchy_transpose {m : ℕ} (w y : Fin m → ℂ) :
    (stringCauchy (-w) (-y)).det = (stringCauchy y w).det := by
  have h : stringCauchy (-w) (-y) = (stringCauchy y w).transpose := by
    ext i j
    simp only [stringCauchy, Matrix.of_apply, Pi.neg_apply, Matrix.transpose_apply, neg_sub_neg]
  rw [h, Matrix.det_transpose]

-- The normalized column for the transposed matrix records either a
-- shortened string or the minor obtained by dropping a singleton.
private theorem vCauchy_previous {m : ℕ} (w y : Fin (m + 1) → ℂ) (j : Fin (m + 1)) (u : ℂ) :
    ((stringCauchy (-w) (-y)).updateCol j (normalizedStringColumn (-w) j (-u))).det =
      if u = w j then (stringCauchy (y ∘ j.succAbove) (w ∘ j.succAbove)).det
      else (u - w j) * (stringCauchy (update y j u) w).det := by
  by_cases h : u = w j
  · rw [ite_eq_left h, h]
    change ((stringCauchy (-w) (-y)).updateCol j (normalizedStringColumn (-w) j ((-w) j))).det = _
    rw [det_normalizedStringColumn_at_endpoint]
    exact vCauchy_transpose _ _
  rw [ite_eq_right h]
  have hscale : normalizedStringColumn (-w) j (-u) =
      (u - w j) • fun i => ((-w) i - -u)⁻¹ := by
    funext i
    simp only [normalizedStringColumn, Pi.neg_apply, neg_sub_neg, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl, mul_inv_cancel₀ (sub_ne_zero.mpr h)]
    · rw [ite_eq_right hi, div_eq_mul_inv]
  have hcol : (stringCauchy (-w) (-y)).updateCol j (fun i => ((-w) i - -u)⁻¹) =
      stringCauchy (-w) (-(update y j u)) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp only [Matrix.updateCol_self, stringCauchy, Matrix.of_apply, Pi.neg_apply, update_self]
    · simp only [Matrix.updateCol_ne hl, stringCauchy, Matrix.of_apply, Pi.neg_apply, update_of_ne hl]
  rw [hscale, Matrix.det_updateCol_smul, hcol, vCauchy_transpose]

/-- The endpoint analogue of Borodin–Corwin `resexptilde` for the
replacement deformation in BCF `mukprop`. Each possible last extension
contributes its residue, or a new singleton with no residue. -/
private theorem vCauchy_recurrence {m : ℕ} (w y u : Fin (m + 1) → ℂ)
    (hy : Injective y) (hy0 : ∀ j, y j ≠ 0) (hsep : ∀ i l, y i ≠ w l)
    (hw : ∀ j i, i ≠ j → w i ≠ u j) (hu : ∀ j i, i ≠ j → u j ≠ y i) :
    (∑ j, (1 / y j * ∏ l ∈ univ.erase j, (u j - w l) / (u j - y l)) *
      (if u j = w j then (stringCauchy (y ∘ j.succAbove) (w ∘ j.succAbove)).det
      else (u j - w j) * (stringCauchy (update y j (u j)) w).det)) =
      (1 - ∏ i, w i / y i) * (stringCauchy y w).det := by
  have hy' : Injective (-y) := fun _ _ h => hy (neg_injective h)
  have hy0' (j) : (-y) j ≠ 0 := neg_ne_zero.mpr (hy0 j)
  have hsep' (i l) : (-w) i ≠ (-y) l := neg_injective.ne (hsep l i).symm
  -- Use the normalized column identity on the transposed determinant.
  have he (j : Fin (m + 1)) := normalized_string_weight (-w) (-y) hy' hsep' j (-u j)
    (fun i hi => neg_injective.ne (hw j i hi)) (fun i hi => neg_injective.ne (hu j i hi))
  have hd (j : Fin (m + 1)) :
      (1 / y j * ∏ l ∈ univ.erase j, (u j - w l) / (u j - y l)) *
        (if u j = w j then (stringCauchy (y ∘ j.succAbove) (w ∘ j.succAbove)).det
        else (u j - w j) * (stringCauchy (update y j (u j)) w).det) =
      (stringCauchy (-w) (-y)).det *
        (((∏ l, ((-y) j - (-w) l)) / ∏ l ∈ univ.erase j, ((-y) j - (-y) l)) / (-y) j) := by
    rw [← he j, vCauchy_previous]
    simp only [Pi.neg_apply, div_neg, neg_neg, neg_sub_neg, ← neg_sub (u j) (y _),
      ← neg_sub (u j) (w _), neg_div]
  simp_rw [hd]
  rw [← mul_sum, string_residue_sum _ _ _ hy' hy0', vCauchy_transpose, mul_comm]
  simp only [Pi.neg_apply, neg_div_neg_eq]

private theorem vOrbit_ne {m : ℕ} (q : QParameter) (a : Set.Ioo (0 : ℝ) 1)
    (r : Fin m → ℝ) (hr : Injective r) (i j : Fin m) (hij : i ≠ j) (l p : ℕ) :
    (q.1 : ℂ) ^ l * vPoint a.1 (r i) ≠ (q.1 : ℂ) ^ p * vPoint a.1 (r j) := by
  have h := (vString_injective q a (fun k => if k = i then l else p) r hr).ne hij
  simpa only [ite_true, ite_eq_right hij.symm] using h

/-- In the strip version of BCF `mukprop`, summing the predecessor
coefficients for a fixed family gives the next q-Pochhammer factor.
A long string uses the residue of `openV_shift_strings` at its previous
endpoint. A singleton uses the unshifted integral on the common V. -/
private theorem openV_string_recurrence {m k : ℕ} (q : QParameter) (a : Set.Ioo (0 : ℝ) 1)
    (n : Fin (m + 1) → ℕ) (hn : ∀ j, 0 < n j) (hsum : ∑ j, n j = k + 1)
    (r : Fin (m + 1) → ℝ) (hr : Injective r) :
    let w := fun j => vPoint a.1 (r j)
    let y := fun j => (q.1 : ℂ) ^ n j * w j
    let u := fun j => (q.1 : ℂ) ^ (n j - 1) * w j
    (∑ j, (-((q.1 : ℂ) ^ k) / u j) *
      (if n j = 1 then
        (∏ l ∈ univ.erase j, (w j - w l) / (w j - y l)) *
          (stringCauchy (y ∘ j.succAbove) (w ∘ j.succAbove)).det
      else ((∏ l, (u j - w l)) / ∏ l ∈ univ.erase j, (u j - y l)) *
        (stringCauchy (update y j (u j)) w).det)) =
      (1 - (q.1 : ℂ) ^ (k + 1)) * (stringCauchy y w).det := by
  intro w y u
  let Q := (q.1 : ℂ)
  have hq : Q ≠ 0 := Complex.ofReal_ne_zero.mpr q.2.1.ne'
  have hw (i) : w i ≠ 0 := vPoint_ne a _
  have hy (i) : y i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hw i)
  have hself (i) (l : ℕ) (hl : 0 < l) : Q ^ l * w i ≠ w i := by
    have hlt : Q ^ l ≠ 1 := by
      unfold Q
      exact_mod_cast (pow_lt_one₀ q.2.1.le q.2.2 hl.ne').ne
    exact fun he => hlt (mul_right_cancel₀ (hw i) (he.trans (one_mul _).symm))
  have hsep (i j) : y i ≠ w j := by
    rcases eq_or_ne i j with rfl | hij
    · exact hself i _ (hn i)
    · simpa only [pow_zero, one_mul] using vOrbit_ne q a r hr i j hij (n i) 0
  have hwu (j i) (hi : i ≠ j) : w i ≠ u j := by
    simpa only [pow_zero, one_mul] using vOrbit_ne q a r hr i j hi 0 (n j - 1)
  have huy (j i) (hi : i ≠ j) : u j ≠ y i :=
    vOrbit_ne q a r hr j i hi.symm (n j - 1) (n i)
  have h := vCauchy_recurrence w y u (vString_injective q a n r hr) hy hsep hwu huy
  -- Reversing the strings replaces q by its inverse in the finite residue sum.
  have hprod : (∏ i, w i / y i) = (Q ^ (k + 1))⁻¹ := by
    rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    change w i / (Q ^ n i * w i) = _
    field_simp [hw i]
  rw [hprod] at h
  have he : (1 - Q ^ (k + 1)) = -(Q ^ (k + 1)) * (1 - (Q ^ (k + 1))⁻¹) := by
    field_simp
    ring
  rw [he, mul_assoc, ← h, mul_sum]
  apply sum_congr rfl
  intro j _
  -- The endpoint ratio contributes the extra factor of q in the normalization.
  have hstep : y j = Q * u j := by
    dsimp only [y, u, Q]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (hn j)]
  have hf : -(Q ^ (k + 1)) * (1 / y j) = -(Q ^ k) / u j := by
    rw [hstep, pow_succ]
    field_simp
  rw [← mul_assoc, ← mul_assoc, hf, mul_assoc]
  by_cases hj : n j = 1
  · have hu : u j = w j := by simp only [u, hj, Nat.sub_self, pow_zero, one_mul]
    rw [ite_eq_left hj, ite_eq_left hu, hu]
  · have hu : u j ≠ w j := hself j _ (by have := hn j; omega)
    rw [ite_eq_right hj, ite_eq_right hu,
      ← prod_erase_mul univ (fun l => u j - w l) (mem_univ j), prod_div_distrib]
    ring

end
end
