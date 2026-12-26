module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingParts.Determinants
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate
import all PathLaws.Macdonald.BranchingParts.ColumnPoles
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.BranchingParts.MatrixStrip
import all PathLaws.Macdonald.BranchingParts.StripNormalization
import all PathLaws.Macdonald.BranchingParts.ReferenceWeight
public import Mathlib.Data.Pi.Interval

/-! The strip-coefficient recurrences used in the replacement proof of
Borodin–Corwin `piereEqn` and `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {n : ℕ}

private lemma sum_powerset_without_last {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin (n + 1)) → M) :
    (∑ S ∈ (univ.erase (Fin.last n)).powerset, f S) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset, f (S.map Fin.castSuccEmb) := by
  classical
  symm
  refine sum_nbij (fun U => U.map Fin.castSuccEmb) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U _
    apply mem_powerset.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    exact mem_erase.mpr ⟨Fin.castSucc_ne_last i, mem_univ _⟩
  · intro U _ V _ h
    exact map_injective _ h
  · intro U hU
    let V := univ.filter fun i : Fin n => i.castSucc ∈ U
    refine ⟨V, mem_powerset.mpr (subset_univ _), ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last =>
      have hn : Fin.last n ∉ U := fun h => ne_of_mem_erase (mem_powerset.mp hU h) rfl
      simp [Fin.castSucc_ne_last, hn]
    | cast i =>
      change Fin.castSuccEmb i ∈ _ ↔ _
      simp [V]

private lemma reference_det_ne_zero (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1) :
    let J := forcedUpperSet lam nu
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    (Matrix.of ((J.map Fin.castSuccEmb).piecewise (scaledStripMatrix a x y lam nu)
      (stripMatrix a x y lam nu false))).det ≠ 0 := by
  intro J a x y
  have ha : a ≠ 0 := by
    change (t.1 : ℂ) / (q.1 : ℂ) ≠ 0
    exact div_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast q.2.1.ne')
  have hU (j : Fin n) (hj : nu j = lam j.castSucc + 1) : j ∈ J :=
    mem_filter.mpr ⟨mem_univ _, hj⟩
  have hL (j : Fin n) (hj : nu j = lam j.succ) : j ∉ J := by
    intro he
    have hu := (mem_filter.mp he).2
    have h₂ := hl j.castSucc_lt_succ.le
    omega
  obtain ⟨h, hp⟩ := (interlaces_decrement_iff lam nu hb J).mpr ⟨hU, hL⟩
  rw [stripRow_scaled_det, stripRowMatrix a x y lam nu J hU hL]
  refine mul_ne_zero (pow_ne_zero _ ha) (borderedCauchy_det_ne_zero _ _ _
    (spectral_injective q t ht lam hl) (selectedY_injective q t ht nu lam hn hl J h hp)
    (forcedRows_admissible q t ht lam nu hl hb J hU hL 1) ?_)
  intro j i c hc
  unfold forcedRows at hc
  split at hc
  · exact fun hzero => one_ne_zero ((congrArg Prod.snd (Option.some.inj hc)).trans hzero)
  · split at hc
    · exact fun hzero => one_ne_zero ((congrArg Prod.snd (Option.some.inj hc)).trans hzero)
    · contradiction

private lemma strip_pieri_recurrence (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1) (z : ℂ) :
    (1 + z) * (∑ S ∈ (univ : Finset (Fin n)).powerset, z ^ S.card * rowCoefficient q t nu lam S) =
      ∑ S ∈ (univ : Finset (Fin (n + 1))).powerset, z ^ S.card * columnCoefficient q t nu lam S := by
  let J := forcedUpperSet lam nu
  let J' := J.map Fin.castSuccEmb
  let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
  let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
  let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
  let A := stripMatrix a x y lam nu false
  let C := scaledStripMatrix a x y lam nu
  let Dr := fun S : Finset (Fin n) => (Matrix.of ((S.map Fin.castSuccEmb).piecewise C A)).det
  let Dc := fun S : Finset (Fin (n + 1)) => (Matrix.of (S.piecewise Cᵀ Aᵀ)).det
  let W := rowCoefficient q t nu lam
  let V := columnCoefficient q t nu lam
  -- The two expansions agree on the reference strip and its determinant is nonzero.
  have hDref : Dr J = Dc J' := ref_determinants_eq a x y lam nu
  have hWref : W J = V J' := reference_weights_eq q t ht nu lam hn hl hb
  have hne : Dr J ≠ 0 := reference_det_ne_zero q t ht nu lam hn hl hb
  have he : C (Fin.last n) = A (Fin.last n) := by
    funext i
    simp [A, C, stripMatrix, scaledStripMatrix]
  -- Expand the determinant by rows and by columns, separating the border.
  have hdet := det_pieri (Fin.last n) A C z he
  rw [sum_powerset_without_last] at hdet
  simp only [card_map] at hdet
  change (1 + z) * (∑ S ∈ univ.powerset, z ^ S.card * Dr S) =
    ∑ S ∈ univ.powerset, z ^ S.card * Dc S at hdet
  -- Cross multiply to transfer each expansion to its tableau weights.
  have h₁ : (∑ S ∈ univ.powerset, z ^ S.card * W S) * Dr J =
      W J * (∑ S ∈ univ.powerset, z ^ S.card * Dr S) := by
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro S _
    have e : W S * Dr J = W J * Dr S := rowCoefficient_eq_det q t ht nu lam hn hl hb S
    rw [mul_assoc, e]
    ac_rfl
  have h₂ : (∑ S ∈ univ.powerset, z ^ S.card * V S) * Dr J =
      W J * (∑ S ∈ univ.powerset, z ^ S.card * Dc S) := by
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro S _
    have e : V S * Dc J' = V J' * Dc S := columnCoefficient_eq_det q t ht nu lam hn hl hb S
    rw [mul_assoc, hDref, e, ← hWref]
    ac_rfl
  apply mul_right_cancel₀ hne
  change ((1 + z) * (∑ S ∈ univ.powerset, z ^ S.card * W S)) * Dr J =
    (∑ S ∈ univ.powerset, z ^ S.card * V S) * Dr J
  rw [mul_assoc, h₁, h₂, mul_left_comm, hdet]

private lemma sum_castSucc_erase_last {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) → M) :
    ∑ i ∈ univ.erase (Fin.last n), f i = ∑ i : Fin n, f i.castSucc := by
  have hmap : univ.erase (Fin.last n) = univ.map Fin.castSuccEmb := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  rw [hmap, sum_map]
  rfl

private lemma strip_first_difference_recurrence (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    (∏ j, y j) *
      (∑ S ∈ (univ : Finset (Fin n)).powerset, (-1 : ℂ) ^ S.card *
        (((∑ i, x i) - ∑ j, selectedY a y S j) * rowCoefficient q t nu lam S)) =
      (∏ i, x i) * ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (-a⁻¹) ^ S.card * rowCoefficient q t nu lam S := by
  intro a x y
  let k := Fin.last n
  let J := forcedUpperSet lam nu
  let Y : Fin (n + 1) → ℂ := Fin.snoc y 0
  let c : Fin (n + 1) → ℂ := Fin.snoc (fun j =>
    if nu j = lam j.castSucc + 1 ∨ nu j = lam j.succ then 0 else 1) 0
  let A := stripMatrix a x y lam nu false
  let B := stripMatrix a x y lam nu true
  let C := scaledStripMatrix a x y lam nu
  let D := fun S : Finset (Fin n) => (Matrix.of ((S.map Fin.castSuccEmb).piecewise C A)).det
  let E := fun S : Finset (Fin n) => (Matrix.of ((S.map Fin.castSuccEmb).piecewise B A)).det
  let W := rowCoefficient q t nu lam
  let L := fun S => (∑ i, x i) - ∑ j, selectedY a y S j
  have ha : a ≠ 0 := by
    change (t.1 : ℂ) / (q.1 : ℂ) ≠ 0
    exact div_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast q.2.1.ne')
  -- At either forced endpoint the Cauchy denominator vanishes at its pivot.
  have hu (j : Fin n) : nu j = lam j.castSucc + 1 → x j.castSucc = a * y j := by
    intro h
    have hq : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
    have hpow := selectedY_eq_pow (q.1 : ℂ) (t.1 : ℂ) hq nu {j} j (fun _ => by omega)
    change selectedY a y {j} j = _ at hpow
    simp only [selectedY, mem_singleton_self, ite_true, decrementParts, h, Nat.add_sub_cancel] at hpow
    unfold x spectral
    rw [hpow, show n - 1 - j.val + 1 = n - j.val by omega]
    rfl
  have hd (j : Fin n) : nu j = lam j.succ → x j.succ = y j := by
    intro h
    simp only [x, y, spectral, Nat.add_sub_cancel, h, Fin.val_succ]
    rw [show n - (j.val + 1) = n - 1 - j.val by omega]
  -- Free rows have numerator one. Forced rows satisfy the same relation with zero.
  have hp (j : Fin n) (i : Fin (n + 1)) (b : Bool) :
      (x i - (if b then a * y j else y j)) * stripColumn a x y lam nu b j i = c j.castSucc := by
    simp only [c, Fin.snoc_castSucc]
    by_cases hU : nu j = lam j.castSucc + 1
    · by_cases hi : i = j.castSucc
      · subst i; cases b <;> simp [stripColumn, hU, hu j hU]
      · simp [stripColumn, hU, hi]
    · by_cases hL : nu j = lam j.succ
      · have hh : lam j.succ ≠ lam j.castSucc + 1 := hL ▸ hU
        by_cases hi : i = j.succ
        · subst i; cases b <;> simp [stripColumn, hL, hh, hd j hL]
        · simp [stripColumn, hL, hh, hi]
      · have h₁ := (hb j).1
        have h₂ := (hb j).2
        have hc := freeRow_ne q t ht lam nu hl j (by omega) (by omega) i
        cases b
        · exact (by simpa [stripColumn, hU, hL] using mul_inv_cancel₀ (sub_ne_zero.mpr hc.1))
        · exact (by simpa [stripColumn, hU, hL] using mul_inv_cancel₀ (sub_ne_zero.mpr hc.2))
  have hp' (j : Fin (n + 1)) (hj : j ≠ k) (i : Fin (n + 1)) :
      (x i - Y j) * A j i = c j ∧ (x i - a * Y j) * B j i = c j := by
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      simpa only [Y, Fin.snoc_castSucc, A, B, stripMatrix, of_apply, Bool.false_eq_true, ite_false, ite_true] using
        And.intro (hp j i false) (hp j i true)
  have hdet := det_first_difference k A B x Y c a
    (by intro i; simp [A, k, stripMatrix]) (fun j hj i => (hp' j hj i).1)
    (fun j hj i => (hp' j hj i).2)
  dsimp only [k] at hdet
  simp_rw [sum_powerset_without_last, prod_castSucc_erase_last, sum_castSucc_erase_last] at hdet
  have hmem (S : Finset (Fin n)) (j : Fin n) :
      j.castSucc ∈ S.map Fin.castSuccEmb ↔ j ∈ S := by
    change Fin.castSuccEmb j ∈ _ ↔ _
    simp
  simp only [Y, Fin.snoc_castSucc, card_map, hmem] at hdet
  change (∏ j, y j) * (∑ S ∈ univ.powerset, (-a) ^ S.card * (L S * E S)) =
    (∏ i, x i) * ∑ S ∈ univ.powerset, (-1 : ℂ) ^ S.card * E S at hdet
  -- Undo row scaling before transferring the bordered identity to strip weights.
  have hscale (S : Finset (Fin n)) : D S = a ^ S.card * E S := stripRow_scaled_det a x y lam nu S
  have htransfer (f : Finset (Fin n) → ℂ) :
      (∑ S ∈ univ.powerset, f S * W S) * D J =
        W J * ∑ S ∈ univ.powerset, f S * D S := by
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro S _
    have hh : W S * D J = W J * D S := rowCoefficient_eq_det q t ht nu lam hn hl hb S
    rw [mul_assoc, hh]
    ac_rfl
  have hl' : (∑ S ∈ univ.powerset, ((-1 : ℂ) ^ S.card * L S) * D S) =
      ∑ S ∈ univ.powerset, (-a) ^ S.card * (L S * E S) := by
    apply sum_congr rfl
    intro S _
    rw [hscale, show -a = (-1 : ℂ) * a by ring, mul_pow]
    ac_rfl
  have hr' : (∑ S ∈ univ.powerset, (-a⁻¹) ^ S.card * D S) =
      ∑ S ∈ univ.powerset, (-1 : ℂ) ^ S.card * E S := by
    apply sum_congr rfl
    intro S _
    rw [hscale, ← mul_assoc, ← mul_pow, neg_mul, inv_mul_cancel₀ ha]
  have href : D J ≠ 0 := reference_det_ne_zero q t ht nu lam hn hl hb
  apply mul_right_cancel₀ href
  change ((∏ j, y j) * ∑ S ∈ univ.powerset, (-1 : ℂ) ^ S.card * (L S * W S)) * D J =
    ((∏ i, x i) * ∑ S ∈ univ.powerset, (-a⁻¹) ^ S.card * W S) * D J
  simp_rw [← mul_assoc ((-1 : ℂ) ^ _) (L _)]
  rw [mul_assoc, mul_assoc, htransfer, htransfer, hl', hr']
  rw [mul_left_comm (∏ j, y j), mul_left_comm (∏ i, x i), hdet]

-- The column vertical factor is written in the coordinates of the upper
-- shape in `piereFormPrime` by increasing exactly the marked endpoint.
private lemma column_vertical_eq (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1)))
    (h : Antitone (incrementParts lam S)) (i j : Fin (n + 1)) (hij : i < j)
    (hi : i ∉ S) (hj : j ∈ S) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let d := incrementParts lam S i - incrementParts lam S j
    let b := j.val - i.val
    upperVerticalKernel Q T (spectral Q T lam) i j =
      ((1 - Q ^ (lam i - lam j) * T ^ (b - 1)) * (1 - Q ^ d * T ^ (b + 1))) /
        ((1 - Q ^ (lam i - lam j) * T ^ b) * (1 - Q ^ d * T ^ b)) := by
  have hd : incrementParts lam S i - incrementParts lam S j + 1 = lam i - lam j := by
    have he := h hij.le
    simp only [incrementParts, hi, hj, ite_false, ite_true, add_zero] at he ⊢
    omega
  have he := verticalKernel_eq q t ht (incrementParts lam S) h i j hij
  dsimp only at he ⊢
  simp only [verticalKernel, spectral_increment, hi, hj, ite_false, ite_true, hd] at he
  exact he

-- Shapes outside the weak interlacing bounds contribute zero on both
-- sides, even before summing over vertical marks.
private lemma stripCoefficients_zero_of_not_between (q : QParameter) (t : TParameter)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (h : ¬ ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1) :
    (∀ S, rowCoefficient q t nu lam S = 0) ∧ (∀ S, columnCoefficient q t nu lam S = 0) := by
  constructor
  · intro S
    apply dite_eq_right
    rintro ⟨hs, hp⟩
    apply h
    intro j
    have hsj := hs j
    by_cases hj : j ∈ S
    · have hj' := hp j hj
      simp only [decrementParts, hj, ite_true] at hsj
      omega
    · simp only [decrementParts, hj, ite_false, Nat.sub_zero] at hsj
      omega
  · intro S
    apply dite_eq_right
    intro hs
    apply h
    intro j
    have hsj := hs j
    by_cases h₁ : j.castSucc ∈ S <;> by_cases h₂ : j.succ ∈ S <;>
      simp only [incrementParts, h₁, h₂, ite_true, ite_false, Nat.add_zero] at hsj <;> omega

-- Translate the lower shapes by a fixed vertical strip. The image box
-- keeps precisely the positive marked coordinates, so subtraction in
-- its inverse has no saturation.
private lemma sum_increment_box {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin n)) (b : Fin n → ℕ) (f : (Fin n → ℕ) → (Fin n → ℕ) → M) :
    let up := fun (u : Fin n → ℕ) i => u i + if i ∈ S then 1 else 0
    let down := fun (v : Fin n → ℕ) i => v i - if i ∈ S then 1 else 0
    (∑ u ∈ Iic b, f u (up u)) =
      ∑ v ∈ (Iic (up b)).filter (fun v => ∀ i ∈ S, 0 < v i), f (down v) v := by
  classical
  intro up down
  have inv (u : Fin n → ℕ) : down (up u) = u := by
    funext i
    exact Nat.add_sub_cancel_right (u i) (if i ∈ S then 1 else 0)
  refine sum_nbij up ?_ ?_ ?_ ?_
  · intro u hu
    refine mem_filter.mpr ⟨mem_Iic.mpr fun i => Nat.add_le_add_right (mem_Iic.mp hu i) _, ?_⟩
    intro i hi
    simp [up, hi]
  · intro u _ v _ he
    exact (inv u).symm.trans ((congrArg down he).trans (inv v))
  · intro v hv
    have hvle := mem_Iic.mp (mem_filter.mp hv).1
    have hpos := (mem_filter.mp hv).2
    refine ⟨down v, mem_Iic.mpr ?_, ?_⟩
    · intro i
      have he := hvle i
      change v i ≤ b i + (if i ∈ S then 1 else 0) at he
      exact (Nat.sub_le_iff_le_add.mpr he)
    · funext i
      apply Nat.sub_add_cancel
      by_cases hi : i ∈ S
      · simpa only [hi, ite_true] using Nat.succ_le_of_lt (hpos i hi)
      · simp [hi]
  · intro u _
    rw [inv]

end
end PathLaws.Macdonald
