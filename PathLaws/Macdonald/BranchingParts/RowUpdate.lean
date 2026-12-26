module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.BranchingParts.Determinants
import all PathLaws.Macdonald.BranchingParts.StripWeights

/-! Bordered Cauchy determinants for the strip recurrences in Borodin–Corwin
`piereEqn` and `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset Matrix KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private def cauchyEntry (z u : K) (p : Option (Fin (n + 1) × K)) (i : Fin (n + 1)) : K :=
  match p with
  | none => (z - u)⁻¹
  | some (k, c) => if i = k then c else 0

-- A forced row keeps one entry when its Cauchy denominator vanishes.
-- The last row is the border of ones.
private def borderedCauchy (x : Fin (n + 1) → K) (y : Fin n → K)
    (p : Fin n → Option (Fin (n + 1) × K)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.snoc (fun j i => cauchyEntry (x i) (y j) (p j) i) (fun _ => 1))

private def admissibleRow (x : Fin (n + 1) → K) (y : K) (p : Option (Fin (n + 1) × K)) : Prop :=
  p.elim (∀ i, x i ≠ y) (fun z => x z.1 = y)

private lemma cauchyEntry_mul (x : Fin (n + 1) → K) (y : K)
    (p : Option (Fin (n + 1) × K)) (i : Fin (n + 1))
    (h : admissibleRow x y p) :
    (x i - y) * cauchyEntry (x i) y p i = if p.isNone then 1 else 0 := by
  cases p with
  | none => exact mul_inv_cancel₀ (sub_ne_zero.mpr (h i))
  | some p =>
    obtain ⟨j, z⟩ := p
    by_cases hi : i = j
    · subst i
      change x j = y at h
      simp [cauchyEntry, h]
    · simp [cauchyEntry, hi]

private lemma prod_castSucc_erase_last (f : Fin (n + 1) → K) :
    ∏ i ∈ univ.erase (Fin.last n), f i = ∏ i : Fin n, f i.castSucc := by
  have hmap : univ.erase (Fin.last n) = univ.map Fin.castSuccEmb := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  rw [hmap, prod_map]
  rfl

private lemma prod_castSucc_erase (f : Fin (n + 1) → K) (m : Fin n) :
    ∏ i ∈ (univ.erase (Fin.last n)).erase m.castSucc, f i =
      ∏ i ∈ univ.erase m, f i.castSucc := by
  have hmap : univ.erase (Fin.last n) = univ.map Fin.castSuccEmb := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  rw [hmap, ← show Fin.castSuccEmb m = m.castSucc from rfl, ← map_erase, prod_map]
  rfl

private lemma borderedCauchy_lower_update (x : Fin (n + 1) → K) (y : Fin n → K)
    (p : Fin n → Option (Fin (n + 1) × K)) (m : Fin n) (z : K) (hm : p m = none)
    (hp : ∀ j, admissibleRow x (y j) (p j))
    (hx : ∀ i, x i ≠ z) (hy : ∀ j ≠ m, y j ≠ y m) :
    (borderedCauchy x (Function.update y m z) p).det =
      (borderedCauchy x y p).det * (∏ j ∈ univ.erase m, (y j - z) / (y j - y m)) *
        (∏ i, (x i - y m) / (x i - z)) := by
  let k := Fin.last n
  let Y : Fin (n + 1) → K := Fin.snoc y 0
  let c : Fin (n + 1) → K := Fin.snoc (fun j => if (p j).isNone then 1 else 0) 0
  have h₁ : c m.castSucc = 1 := by simp [c, hm]
  have h₂ (j : Fin (n + 1)) (hj : j ≠ m.castSucc) :
      borderedCauchy x (Function.update y m z) p j = borderedCauchy x y p j := by
    induction j using Fin.lastCases with
    | last => funext i; simp [borderedCauchy]
    | cast j =>
      have hj' : j ≠ m := fun h => hj (congrArg Fin.castSucc h)
      funext i
      simp [borderedCauchy, hj']
  have h₃ (j : Fin (n + 1)) (hj : j ≠ k) (i : Fin (n + 1)) :
      (x i - Y j) * borderedCauchy x y p j i = c j := by
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      simpa only [Y, c, borderedCauchy, of_apply, Fin.snoc_castSucc] using
        cauchyEntry_mul x (y j) (p j) i (hp j)
  have h₄ (i : Fin (n + 1)) : (x i - z) * borderedCauchy x (Function.update y m z) p m.castSucc i = 1 := by
    simp [borderedCauchy, cauchyEntry, hm, sub_ne_zero.mpr (hx i)]
  have h₅ (j : Fin (n + 1)) (hj : j ∈ (univ.erase k).erase m.castSucc) : Y j ≠ Y m.castSucc := by
    induction j using Fin.lastCases with
    | last => exact (ne_of_mem_erase (mem_of_mem_erase hj) rfl).elim
    | cast j =>
      have hj' : j ≠ m := fun h => ne_of_mem_erase hj (congrArg Fin.castSucc h)
      simpa [Y] using hy j hj'
  have h := det_lower_step k m.castSucc (borderedCauchy x y p)
    (borderedCauchy x (Function.update y m z) p) x Y c z
    (Fin.castSucc_ne_last m) h₁ (by intro i; simp [k, borderedCauchy]) h₂ h₃ h₄ hx h₅
  rw [prod_castSucc_erase] at h
  simpa only [Y, Fin.snoc_castSucc] using h

private lemma borderedCauchy_upper_update (x : Fin (n + 1) → K) (y : Fin n → K)
    (p : Fin n → Option (Fin (n + 1) × K)) (m : Fin (n + 1)) (z : K)
    (hp : ∀ j, admissibleRow x (y j) (p j))
    (hm : ∀ j i z', p j = some (i, z') → i ≠ m)
    (hx : ∀ i ≠ m, x m ≠ x i) (hy : ∀ j, z ≠ y j) :
    (borderedCauchy (Function.update x m z) y p).det =
      (borderedCauchy x y p).det * (∏ i ∈ univ.erase m, (z - x i) / (x m - x i)) *
        (∏ j, (x m - y j) / (z - y j)) := by
  let k := Fin.last n
  let Y : Fin (n + 1) → K := Fin.snoc y 0
  let c : Fin (n + 1) → K := Fin.snoc (fun j => if (p j).isNone then 1 else 0) 0
  let X := Function.update x m z
  have he (j : Fin (n + 1)) (i : Fin (n + 1)) (hi : i ≠ m) :
      borderedCauchy X y p j i = borderedCauchy x y p j i := by
    induction j using Fin.lastCases <;> simp [borderedCauchy, X, hi]
  have ha (j : Fin (n + 1)) (hj : j ≠ k) (i : Fin (n + 1)) :
      (x i - Y j) * borderedCauchy x y p j i = c j := by
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      simpa only [Y, c, borderedCauchy, of_apply, Fin.snoc_castSucc] using
        cauchyEntry_mul x (y j) (p j) i (hp j)
  have hb (j : Fin (n + 1)) (hj : j ≠ k) :
      (z - Y j) * borderedCauchy X y p j m = c j := by
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j =>
      simp only [borderedCauchy, of_apply, Fin.snoc_castSucc, c, Y, X, Function.update_self]
      rcases e : p j with _ | ⟨i, w⟩
      · exact mul_inv_cancel₀ (sub_ne_zero.mpr (hy j))
      · simp [cauchyEntry, (hm j i w e).symm]
  have hy' (j : Fin (n + 1)) (hj : j ≠ k) : z ≠ Y j := by
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => simpa [Y] using hy j
  have h := det_upper_step k m (borderedCauchy x y p) (borderedCauchy X y p) x Y c z
    (by intro i; simp [k, borderedCauchy]) (by simp [k, borderedCauchy])
    he ha hb hx hy'
  rw [prod_castSucc_erase_last] at h
  simpa only [Y, Fin.snoc_castSucc] using h

private def decrementParts (nu : Fin n → ℕ) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  nu i - if i ∈ S then 1 else 0

private def selectedY (a : K) (y : Fin n → K) (S : Finset (Fin n)) (i : Fin n) : K :=
  if i ∈ S then a * y i else y i

private lemma spectral_div_tpow_norm (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (hn : Antitone nu) (i j : Fin n) (hij : i ≤ j)
    (b : ℕ) (hb : b ≤ j.val - i.val) :
    ‖spectral (q.1 : ℂ) (t.1 : ℂ) nu i / ((t.1 : ℂ) ^ b * spectral (q.1 : ℂ) (t.1 : ℂ) nu j)‖ ≤ 1 := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  have hQ : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have he : T ^ b * (Q ^ nu j * T ^ (n - 1 - j.val)) = Q ^ nu j * T ^ (b + (n - 1 - j.val)) := by
    rw [pow_add, mul_left_comm]
  have hb' : b + (n - 1 - j.val) ≤ n - 1 - i.val := by omega
  change ‖spectral Q T nu i / (T ^ b * spectral Q T nu j)‖ ≤ 1
  unfold spectral
  rw [he, ← div_mul_div_comm]
  simp only [div_eq_mul_inv, ← pow_sub₀ Q hQ (hn hij), ← pow_sub₀ T hT hb']
  exact psi_arg_bound q t _ _

private lemma spectral_decrement {q t : K} (hq : q ≠ 0) (nu : Fin n → ℕ) (S : Finset (Fin n))
    (hpos : ∀ i ∈ S, 0 < nu i) (i : Fin n) :
    spectral q t (decrementParts nu S) i = if i ∈ S then spectral q t nu i / q else spectral q t nu i := by
  by_cases hi : i ∈ S
  · simp only [decrementParts, hi, ite_true, spectral]
    apply (eq_div_iff hq).mpr
    have hn : nu i - 1 + 1 = nu i := by have := hpos i hi; omega
    rw [mul_right_comm, ← pow_succ, hn]
  · simp [spectral, decrementParts, hi]

private def rowStripWeight (q : QParameter) (t : TParameter) (nu : Fin n → ℕ)
    (lam : Fin (n + 1) → ℕ) (S : Finset (Fin n)) (h : Interlaces (decrementParts nu S) lam) : ℂ :=
  macdonaldPsi q t (decrementParts nu S) lam h *
    ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      verticalTerm (verticalKernel (q.1 : ℂ) (t.1 : ℂ) (spectral (q.1 : ℂ) (t.1 : ℂ) nu)) S i j

private lemma rowStripWeight_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (m : Fin n) (S : Finset (Fin n)) (hm : m ∉ S) (hp : ∀ i ∈ insert m S, 0 < nu i)
    (h : Interlaces (decrementParts nu S) lam) (h' : Interlaces (decrementParts nu (insert m S)) lam) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let z := selectedY a y S
    rowStripWeight q t nu lam (insert m S) h' = rowStripWeight q t nu lam S h *
      (a * (∏ i ∈ univ.erase m, (z i - a * y m) / (z i - y m)) *
        (∏ i, (x i - y m) / (x i - a * y m))) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := spectral Q T lam
  let y := spectral Q T nu
  have hQ : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have hdec : decrementParts nu (insert m S) m + 1 = decrementParts nu S m := by
    have hpos := hp m (mem_insert_self ..)
    simp [decrementParts, hm]
    omega
  have hfix (j : Fin n) (hj : j ≠ m) :
      decrementParts nu (insert m S) j = decrementParts nu S j := by
    simp [decrementParts, hj]
  -- Decrementing m changes only horizontal factors with an endpoint at m.
  have hPsi := macdonaldPsi_lower_decrement q t ht _ _ lam h h' hl m hdec hfix
  dsimp only at hPsi
  have hspec (i : Fin n) : spectral (q.1 : ℂ) (t.1 : ℂ) (decrementParts nu S) i =
      if i ∈ S then y i / Q else y i := spectral_decrement hQ nu S (fun j hj => hp j (mem_insert_of_mem hj)) i
  simp only [hspec, hm, ite_false] at hPsi
  -- The unit disk bound keeps every removed vertical factor nonzero.
  have hne (i j : Fin n) (hij : i < j) : shiftRatio Q T (y i / y j) ≠ 0 := by
    apply shiftRatio_ne q t
    simpa only [pow_zero, one_mul] using spectral_div_tpow_norm q t ht nu hn i j hij.le 0 (Nat.zero_le _)
  have hne' (j : Fin n) (hj : m < j) : verticalKernel Q T y m j ≠ 0 := by
    have hb : 1 ≤ j.val - m.val := by omega
    have harg := spectral_div_tpow_norm q t ht nu hn m j hj.le 1 hb
    exact div_ne_zero (shiftRatio_ne q t (by simpa only [pow_one] using harg)) (hne m j hj)
  have hVert := prod_vertical_insert (verticalKernel Q T y) S m hm (fun j hj _ => hne' j hj)
  have hx (i : Fin (n + 1)) : x i ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hT)
  have hy (i : Fin n) : y i ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hT)
  -- Pair the horizontal and vertical factors to recover the row pivot ratio.
  have hMix := lower_mixed_product Q T x y m S hQ hT hx hy
    (fun i hi => hne i m hi) (fun j hj => hne m j hj)
  dsimp only at hPsi hMix ⊢
  unfold rowStripWeight
  change macdonaldPsi q t _ lam h' * _ = macdonaldPsi q t _ lam h * _ * _
  rw [hPsi, hVert]
  simp only [selectedY]
  dsimp only [x, y, Q, T] at hMix
  rw [← hMix]
  dsimp only [x, y, Q, T]
  ring

private lemma selectedY_insert (a : K) (y : Fin n → K) (S : Finset (Fin n)) (m : Fin n) :
    selectedY a y (insert m S) = Function.update (selectedY a y S) m (a * y m) := by
  funext i
  by_cases hi : i = m
  · subst i; simp [selectedY]
  · simp [selectedY, hi]

private lemma rowWeight_matches_det_on_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (m : Fin n) (S : Finset (Fin n)) (hm : m ∉ S) (hp : ∀ i ∈ insert m S, 0 < nu i)
    (h : Interlaces (decrementParts nu S) lam) (h' : Interlaces (decrementParts nu (insert m S)) lam)
    (p : Fin n → Option (Fin (n + 1) × ℂ)) (hf : p m = none)
    (a : ℂ) (ha : a = (t.1 : ℂ) / (q.1 : ℂ))
    (x : Fin (n + 1) → ℂ) (hx : x = spectral (q.1 : ℂ) (t.1 : ℂ) lam)
    (y : Fin n → ℂ) (hy : y = spectral (q.1 : ℂ) (t.1 : ℂ) nu)
    (hc : ∀ j, admissibleRow x (selectedY a y S j) (p j))
    (hx' : ∀ i, x i ≠ a * y m)
    (hy' : ∀ j ≠ m, selectedY a y S j ≠ y m) :
    let D := fun U : Finset (Fin n) => a ^ U.card * (borderedCauchy x (selectedY a y U) p).det
    rowStripWeight q t nu lam (insert m S) h' * D S =
      rowStripWeight q t nu lam S h * D (insert m S) := by
  -- Match the weight and determinant updates without dividing by a determinant.
  have hW := rowStripWeight_insert q t ht nu lam hn hl m S hm hp h h'
  simp only [← ha, ← hx, ← hy] at hW
  have hz : selectedY a y S m = y m := by simp [selectedY, hm]
  have hD := borderedCauchy_lower_update x (selectedY a y S) p m (a * y m) hf hc hx'
    (by simpa only [hz] using hy')
  rw [← selectedY_insert, hz] at hD
  dsimp only at hW ⊢
  rw [hW, hD, card_insert_of_notMem hm, pow_succ]
  ac_rfl

private lemma selectedY_eq_pow (q t : K) (hq : q ≠ 0) (nu : Fin n → ℕ) (S : Finset (Fin n))
    (i : Fin n) (hp : i ∈ S → 0 < nu i) :
    selectedY (t / q) (spectral q t nu) S i =
      q ^ decrementParts nu S i * t ^ (n - 1 - i.val + if i ∈ S then 1 else 0) := by
  by_cases hi : i ∈ S
  · simp only [selectedY, spectral, decrementParts, hi, ite_true, pow_succ]
    have hn : nu i - 1 + 1 = nu i := by have := hp hi; omega
    nth_rw 1 [← hn, pow_succ]
    field_simp [hq]
  · simp [selectedY, spectral, decrementParts, hi]

private lemma spectral_monomial_lt (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    {a b k l : ℕ} (h : b ≤ a) (h' : l ≤ k) (hs : b < a ∨ l < k) :
    q.1 ^ a * t.1 ^ k < q.1 ^ b * t.1 ^ l := by
  have hqle := (pow_le_pow_iff_right_of_lt_one₀ q.2.1 q.2.2).mpr h
  have htle := (pow_le_pow_iff_right_of_lt_one₀ ht t.2.2).mpr h'
  rcases hs with hs | hs
  · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ q.2.1 q.2.2 hs)
      (pow_pos ht _)).trans_le (mul_le_mul_of_nonneg_left htle (pow_nonneg q.2.1.le _))
  · exact (mul_le_mul_of_nonneg_right hqle (pow_nonneg ht.le _)).trans_lt
      (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ ht t.2.2 hs) (pow_pos q.2.1 _))

-- Both centers of an ordinary row lie strictly between neighboring
-- upper spectral coordinates.
private lemma freeRow_ne (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (hl : Antitone lam)
    (j : Fin n) (hj₁ : lam j.succ < nu j) (hj₂ : nu j ≤ lam j.castSucc)
    (i : Fin (n + 1)) :
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    x i ≠ y j ∧ x i ≠ (t.1 : ℂ) / (q.1 : ℂ) * y j := by
  have hq : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
  have hz := selectedY_eq_pow (q.1 : ℂ) (t.1 : ℂ) hq nu {j} j (fun _ => by omega)
  simp only [selectedY, mem_singleton_self, ite_true, decrementParts, spectral] at hz
  have hval : n - 1 - j.val + 1 = n - j.val := by omega
  rw [hval] at hz
  dsimp only [spectral, Nat.add_sub_cancel]
  rw [hz]
  by_cases hle : i ≤ j.castSucc
  · have hi : i.val ≤ j.val := hle
    have hn : nu j ≤ lam i := hj₂.trans (hl hle)
    have h₁ := spectral_monomial_lt q t ht hn
      (show n - 1 - j.val ≤ n - i.val by omega) (Or.inr (show n - 1 - j.val < n - i.val by omega))
    have h₂ := spectral_monomial_lt q t ht (show nu j - 1 ≤ lam i by omega)
      (show n - j.val ≤ n - i.val by omega) (Or.inl (show nu j - 1 < lam i by omega))
    exact ⟨by exact_mod_cast h₁.ne, by exact_mod_cast h₂.ne⟩
  · have hi : j.val + 1 ≤ i.val := by
      have hlt := lt_of_not_ge hle
      change j.val < i.val at hlt
      omega
    have hn : lam i ≤ lam j.succ := hl (show j.succ ≤ i from hi)
    have h₁ := spectral_monomial_lt q t ht (show lam i ≤ nu j by omega)
      (show n - i.val ≤ n - 1 - j.val by omega) (Or.inl (show lam i < nu j by omega))
    have h₂ := spectral_monomial_lt q t ht (show lam i ≤ nu j - 1 by omega)
      (show n - i.val ≤ n - j.val by omega) (Or.inr (show n - i.val < n - j.val by omega))
    exact ⟨by exact_mod_cast h₁.ne', by exact_mod_cast h₂.ne'⟩

private def forcedRows (a : K) (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) :
    Fin n → Option (Fin (n + 1) × K) :=
  fun j => if nu j = lam j.castSucc + 1 then some (j.castSucc, a)
    else if nu j = lam j.succ then some (j.succ, 1) else none

private lemma interlaces_decrement_iff (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (S : Finset (Fin n)) :
    (Interlaces (decrementParts nu S) lam ∧ ∀ j ∈ S, 0 < nu j) ↔
      (∀ j, nu j = lam j.castSucc + 1 → j ∈ S) ∧
        ∀ j, nu j = lam j.succ → j ∉ S := by
  constructor
  · rintro ⟨h, hh⟩
    constructor
    · intro j hj
      by_contra hj'
      have e := (h j).1
      simp [decrementParts, hj', hj] at e
    · intro j hj hj'
      have e := (h j).2
      have p := hh j hj'
      simp only [decrementParts, hj', ite_true] at e
      omega
  · rintro ⟨hu, hl⟩
    have hp (j : Fin n) (hj : j ∈ S) : lam j.succ < nu j :=
      lt_of_le_of_ne (hb j).1 (fun e => hl j e.symm hj)
    refine ⟨?_, fun j hj => (Nat.zero_le _).trans_lt (hp j hj)⟩
    intro j
    by_cases hj : j ∈ S
    · simp only [decrementParts, hj, ite_true]
      have h₁ := hp j hj
      have h₂ := (hb j).2
      omega
    · simp only [decrementParts, hj, ite_false, Nat.sub_zero]
      have h₁ := hb j
      have h₂ : nu j ≠ lam j.castSucc + 1 := fun e => hj (hu j e)
      omega

private lemma forcedRows_admissible (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (nu : Fin n → ℕ) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (S : Finset (Fin n))
    (hu : ∀ j, nu j = lam j.castSucc + 1 → j ∈ S)
    (hd : ∀ j, nu j = lam j.succ → j ∉ S) (c : ℂ) (j : Fin n) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    admissibleRow x (selectedY a y S j) (forcedRows c lam nu j) := by
  have hQ : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
  let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
  let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
  let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
  change admissibleRow x (selectedY a y S j) (forcedRows c lam nu j)
  by_cases hj : nu j = lam j.castSucc + 1
  · have hpos : 0 < nu j := by omega
    have he := selectedY_eq_pow (q.1 : ℂ) (t.1 : ℂ) hQ nu S j (fun _ => hpos)
    rw [forcedRows, ite_eq_left hj]
    change x j.castSucc = selectedY a y S j
    simp only [decrementParts, hu j hj, ite_true, hj, Nat.add_sub_cancel] at he
    rw [he]
    have hex : n - 1 - j.val + 1 = n - j.val := by omega
    simp only [x, spectral, Nat.add_sub_cancel, Fin.val_castSucc, hex]
  · by_cases hj' : nu j = lam j.succ
    · rw [forcedRows, ite_eq_right hj, ite_eq_left hj']
      change x j.succ = selectedY a y S j
      simp only [selectedY, hd j hj', ite_false, x, y, spectral, hj', Nat.add_sub_cancel, Fin.val_succ]
      have hex : n - (j.val + 1) = n - 1 - j.val := by omega
      rw [hex]
    · have hj₁ := (hb j).1
      have hj₂ := (hb j).2
      have hf := freeRow_ne q t ht lam nu hl j (by omega) (by omega)
      simp only [forcedRows, ite_eq_right hj, ite_eq_right hj', admissibleRow, Option.elim_none]
      intro i
      by_cases hs : j ∈ S
      · simpa only [selectedY, hs, ite_true] using (hf i).2
      · simpa only [selectedY, hs, ite_false] using (hf i).1

private lemma selectedY_injective (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (S : Finset (Fin n)) (hs : Interlaces (decrementParts nu S) lam) (hp : ∀ i ∈ S, 0 < nu i) :
    Function.Injective (selectedY ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) nu) S) := by
  have hq : (q.1 : ℂ) ≠ 0 := by exact_mod_cast q.2.1.ne'
  let r (i : Fin n) : ℕ := n - 1 - i.val + if i ∈ S then 1 else 0
  have hne (i j : Fin n) (hij : i < j) :
      selectedY ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) nu) S i ≠
        selectedY ((t.1 : ℂ) / (q.1 : ℂ)) (spectral (q.1 : ℂ) (t.1 : ℂ) nu) S j := by
    have hm : decrementParts nu S j ≤ decrementParts nu S i :=
      (hs j).1.trans ((hl (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; omega)).trans (hs i).2)
    have h₁ : r j ≤ r i := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [r, hi, hj] <;> omega
    have h₂ : decrementParts nu S j < decrementParts nu S i ∨ r j < r i := by
      by_cases hi : i ∈ S
      · exact Or.inr (by by_cases hj : j ∈ S <;> simp [r, hi, hj] <;> omega)
      by_cases hj : j ∈ S
      · have hj₀ := hp j hj
        have hij' := hn hij.le
        exact Or.inl (by simp [decrementParts, hi, hj]; omega)
      · exact Or.inr (by simp [r, hi, hj]; omega)
    have hlt := spectral_monomial_lt q t ht hm h₁ h₂
    rw [selectedY_eq_pow _ _ hq _ _ _ (hp i), selectedY_eq_pow _ _ hq _ _ _ (hp j)]
    change (q.1 : ℂ) ^ decrementParts nu S i * (t.1 : ℂ) ^ r i ≠
      (q.1 : ℂ) ^ decrementParts nu S j * (t.1 : ℂ) ^ r j
    exact_mod_cast hlt.ne
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hne i j hij he).elim
  · rfl
  · exact (hne j i hji he.symm).elim

-- The row shift identity with all pivot conditions discharged by the
-- two strip selections. The only legal additions are ordinary rows.
private lemma rowDeterminant_insert (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1)
    (m : Fin n) (S : Finset (Fin n)) (hm : m ∉ S)
    (h : Interlaces (decrementParts nu S) lam) (hp : ∀ i ∈ S, 0 < nu i)
    (h' : Interlaces (decrementParts nu (insert m S)) lam)
    (hp' : ∀ i ∈ insert m S, 0 < nu i) :
    let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
    let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
    let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
    let D := fun U : Finset (Fin n) =>
      a ^ U.card * (borderedCauchy x (selectedY a y U) (forcedRows 1 lam nu)).det
    rowStripWeight q t nu lam (insert m S) h' * D S =
      rowStripWeight q t nu lam S h * D (insert m S) := by
  let a : ℂ := (t.1 : ℂ) / (q.1 : ℂ)
  let x := spectral (q.1 : ℂ) (t.1 : ℂ) lam
  let y := spectral (q.1 : ℂ) (t.1 : ℂ) nu
  obtain ⟨hu, hd⟩ := (interlaces_decrement_iff lam nu hb S).mp ⟨h, hp⟩
  have hd' := ((interlaces_decrement_iff lam nu hb (insert m S)).mp ⟨h', hp'⟩).2
  have hu' : nu m ≠ lam m.castSucc + 1 := fun e => hm (hu m e)
  have hd'' : nu m ≠ lam m.succ := fun e => hd' m e (mem_insert_self ..)
  have hf : forcedRows (1 : ℂ) lam nu m = none := by simp [forcedRows, hu', hd'']
  have hne (i : Fin (n + 1)) : x i ≠ a * y m := by
    have hb₁ := (hb m).1
    have hb₂ := (hb m).2
    exact (freeRow_ne q t ht lam nu hl m (by omega) (by omega) i).2
  have hy' (j : Fin n) (hj : j ≠ m) : selectedY a y S j ≠ y m := by
    have hinj := selectedY_injective q t ht nu lam hn hl S h hp
    rwa [← show selectedY a y S m = y m by simp [selectedY, hm], hinj.ne_iff]
  exact rowWeight_matches_det_on_insert q t ht nu lam hn hl m S hm hp' h h'
    (forcedRows 1 lam nu) hf a rfl x rfl y rfl
    (forcedRows_admissible q t ht lam nu hl hb S hu hd 1) hne hy'

end
end PathLaws.Macdonald
