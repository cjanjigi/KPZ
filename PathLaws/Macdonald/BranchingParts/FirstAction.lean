module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.RowSums
import all PathLaws.Macdonald.BranchingParts.Pieri
import all PathLaws.Macdonald.BranchingParts.ShiftCoefficients

/-! Apply the first Macdonald operator to the tableau sum, using the vertical
Pieri expansion before and after the lower-rank shift (Borodin–Corwin `prop5`). -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

-- Remove the common factor (-z)^n in the splitting of the first operator.
private lemma first_snoc (Q T : ℂ) (f : (Fin (n + 1) → ℂ) → ℂ)
    (x : Fin n → ℂ) (z : ℂ) (ht : T ≠ 0) (hz : z ≠ 0) (hx : ∀ i, x i ≠ z) :
    let D := differenceAction Q T 1 (ι := Fin n)
    let g := fun y => f (Fin.snoc y z)
    (Q - 1) * elementary (-z⁻¹) x * differenceAction Q T 1 f (Fin.snoc x z) =
      (Q - T) * (elementary (-z⁻¹) x * D g x) +
      (T - 1) * D (fun y => elementary (-z⁻¹) y * g y) x +
      (Q - 1) * T ^ n * (elementary (-(T * z)⁻¹) x * f (Fin.snoc x (Q * z))) := by
  intro D g
  have hE (w : ℂ) (hw : w ≠ 0) (y : Fin n → ℂ) :
      (∏ i, (y i - w)) = (-w) ^ n * elementary (-w⁻¹) y := by
    have h (i : Fin n) : y i - w = -w * (1 + -w⁻¹ * y i) := by field_simp; ring
    simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, elementary]
  have hD : D (fun y => (-z) ^ n * elementary (-z⁻¹) y * g y) x =
      (-z) ^ n * D (fun y => elementary (-z⁻¹) y * g y) x := by
    unfold D differenceAction
    rw [mul_sum]
    apply sum_congr rfl
    intro I _
    dsimp only
    ac_rfl
  have he := differenceAction_one_snoc Q T z f x hx
  dsimp only at he
  simp_rw [hE z hz, hE (T * z) (mul_ne_zero ht hz)] at he
  dsimp only [D, g] at hD ⊢
  rw [hD, show -(T * z) = T * -z by ring, mul_pow] at he
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr hz))
  linear_combination he

-- Only nonzero coordinates are needed for the Pieri expansion at shifted points.
private lemma first_expand (q : QParameter) (t : TParameter) (x : Fin (n + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0)
    (hd : ∀ mu, differenceAction (q.1 : ℂ) (t.1 : ℂ) 1 (tableauValue q t mu) x =
      firstSum q t mu * tableauValue q t mu x)
    (f : (Fin (n + 1) → ℂ) → ℂ) (s : Finset (Fin (n + 1) → ℕ))
    (c : (Fin (n + 1) → ℕ) → ℂ)
    (he : ∀ y, (∀ i, y i ≠ 0) → f y = ∑ mu ∈ s, c mu * tableauValue q t mu y) :
    differenceAction (q.1 : ℂ) (t.1 : ℂ) 1 f x =
      ∑ mu ∈ s, c mu * (firstSum q t mu * tableauValue q t mu x) := by
  have hscale (I : Finset (Fin (n + 1))) (i) : scale (q.1 : ℂ) I x i ≠ 0 := by
    unfold scale
    split
    · exact mul_ne_zero (by exact_mod_cast q.2.1.ne') (hx i)
    · exact hx i
  simp_rw [← hd, differenceAction, fun I => he _ (hscale I), mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro mu _
  apply sum_congr rfl
  intro I _
  exact mul_left_comm _ _ _

-- Sum the strip identity over all possible output rows.
private lemma box_first (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 2) → ℕ) (hl : Antitone lam) (z : ℂ) (hz : z ≠ 0)
    (x : Fin (n + 1) → ℂ) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let A := rowSeries q t lam (-1) (fun _ => 1)
    let B := rowSeries q t lam (-1) (firstSum q t)
    let C := rowSeries q t lam (-(T / Q)⁻¹) (fun _ => 1)
    (Q - T) * boxSum q t lam z B x +
      (T - 1) * boxSum q t lam z (fun nu => A nu * firstSum q t nu) x +
      (Q - 1) * T ^ (n + 1) * boxSum q t lam (Q * z) C x =
      (Q - 1) * firstSum q t lam * boxSum q t lam z A x := by
  intro Q T A B C
  unfold boxSum
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro nu _
  by_cases hn : Antitone nu
  · simp only [← mul_assoc]
    rw [← add_mul, ← add_mul]
    exact congrArg (· * tableauValue q t nu x) (by
      simpa only [← mul_assoc] using first_coefficients q t ht lam hl nu hn z hz)
  · simp [tableauValue, hn]

-- Apply the induction hypothesis before and after the elementary multiplier.
private lemma first_step (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 2) → ℕ) (hl : Antitone lam) (x : Fin (n + 1) → ℂ) (z : ℂ)
    (hx : ∀ i, x i ≠ 0) (hz : z ≠ 0) (hxz : ∀ i, x i ≠ z)
    (hd : ∀ mu, differenceAction (q.1 : ℂ) (t.1 : ℂ) 1 (tableauValue q t mu) x =
      firstSum q t mu * tableauValue q t mu x) :
    differenceAction (q.1 : ℂ) (t.1 : ℂ) 1 (tableauValue q t lam) (Fin.snoc x z) =
      firstSum q t lam * tableauValue q t lam (Fin.snoc x z) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let f := tableauValue q t lam
  let g := fun y : Fin (n + 1) → ℂ => f (Fin.snoc y z)
  let D := differenceAction Q T 1 (ι := Fin (n + 1))
  let A := rowSeries q t lam (-1) (fun _ => 1)
  let B := rowSeries q t lam (-1) (firstSum q t)
  let C := rowSeries q t lam (-(T / Q)⁻¹) (fun _ => 1)
  have hq : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have ht' : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have hrow (y : Fin (n + 1) → ℂ) (hy : ∀ i, y i ≠ 0) (w u : ℂ) (hw : w ≠ 0) (c) :=
    expand_rows q t ht lam y w u hw c (fun mu hm => tableau_pieri q t ht mu hm y hy u)
  have hA (y : Fin (n + 1) → ℂ) (hy : ∀ i, y i ≠ 0) :
      elementary (-z⁻¹) y * g y = boxSum q t lam z A y := by
    unfold g f
    rw [tableau_lower q t lam y z hz, hrow y hy, neg_mul, inv_mul_cancel₀ hz]
    exact hz
  have hB : elementary (-z⁻¹) x * D g x = boxSum q t lam z B x := by
    have hg : D g x = lowerSum q t lam z (firstSum q t) x := by
      have he := first_expand q t x hx hd g (Iic (fun i : Fin (n + 1) => lam i.castSucc))
        (fun mu => horizontal q t mu lam * lastPower z lam mu)
        (fun y _ => tableauValue_snoc q t lam y z hz _ (fun _ => le_rfl))
      simpa only [lowerSum, mul_assoc] using he
    rw [hg, hrow x hx, neg_mul, inv_mul_cancel₀ hz]
    exact hz
  have hD : D (fun y => elementary (-z⁻¹) y * g y) x =
      boxSum q t lam z (fun nu => A nu * firstSum q t nu) x := by
    have he := first_expand q t x hx hd (fun y => elementary (-z⁻¹) y * g y)
      (Iic (topBox lam)) (fun nu => lastPower z lam nu * A nu) hA
    simpa only [boxSum, mul_assoc] using he
  -- The last shift changes the generating parameter from -1 to -q/t.
  have hC : elementary (-(T * z)⁻¹) x * f (Fin.snoc x (Q * z)) =
      boxSum q t lam (Q * z) C x := by
    have he : -(T * z)⁻¹ * (Q * z) = -(T / Q)⁻¹ := by field_simp
    unfold f
    rw [tableau_lower q t lam x _ (mul_ne_zero hq hz), hrow x hx, he]
    exact mul_ne_zero hq hz
  have hE : elementary (-z⁻¹) x ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    have he : 1 + -z⁻¹ * x i = (z - x i) / z := by field_simp; ring
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr (hxz i).symm) hz
  have hq' : Q ≠ 1 := by change (q.1 : ℂ) ≠ 1; exact_mod_cast q.2.2.ne
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hq') hE)
  change (Q - 1) * elementary (-z⁻¹) x * differenceAction Q T 1 f (Fin.snoc x z) =
    (Q - 1) * elementary (-z⁻¹) x * (firstSum q t lam * g x)
  have hs := first_snoc Q T f x z ht' hz hxz
  dsimp only at hs
  dsimp only [D, g] at hB hD
  rw [hs, hB, hD, hC]
  have hb := box_first q t ht lam hl z hz x
  change _ = (Q - 1) * firstSum q t lam * boxSum q t lam z A x at hb
  rw [← hA x hx] at hb
  refine hb.trans ?_
  ac_rfl

end

end PathLaws.Macdonald
