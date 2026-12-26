module

public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section


open MeasureTheory Filter
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

noncomputable section

namespace OpenMathHelpers

lemma prod_X_add_C_monic {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro i hi
  exact Polynomial.monic_X_add_C (a i)

lemma natDegree_prod_X_add_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C (a i)).ne_zero
        (prod_X_add_C_monic s a).ne_zero, ih]
      simp [hi, Nat.add_comm]

lemma coeff_prod_X_add_C_card {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card = 1 := by
  classical
  have hm := prod_X_add_C_monic s a
  have hd := natDegree_prod_X_add_C s a
  rw [← hd]
  exact hm.coeff_natDegree

lemma coeff_prod_X_add_C_pred {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (hs : s.Nonempty) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (s.card - 1) =
      ∑ i ∈ s, a i := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      intro hs
      by_cases hse : s.Nonempty
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
          (Finset.card_ne_zero.mpr hse)
        have hcard : (insert i s).card - 1 = k + 1 := by
          simp [hi, hk]
        rw [Finset.prod_insert hi, Finset.sum_insert hi, hcard]
        rw [show
          (Polynomial.X + Polynomial.C (a i)) *
              (∏ x ∈ s, (Polynomial.X + Polynomial.C (a x))) =
            (∏ x ∈ s, (Polynomial.X + Polynomial.C (a x))) * Polynomial.X +
              Polynomial.C (a i) * (∏ x ∈ s, (Polynomial.X + Polynomial.C (a x))) by
          ring]
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
        have htop :
            (∏ x ∈ s, (Polynomial.X + Polynomial.C (a x))).coeff (k + 1) = 1 := by
          have hh := coeff_prod_X_add_C_card s a
          rw [hk] at hh
          simpa only [Nat.succ_eq_add_one] using hh
        have hprev :
            (∏ x ∈ s, (Polynomial.X + Polynomial.C (a x))).coeff k =
              ∑ x ∈ s, a x := by
          have hh := ih hse
          rw [hk] at hh
          simpa using hh
        rw [htop, hprev]
        ring
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
        subst s
        simp

lemma natDegree_le_of_coeff_eq_zero (p : Polynomial ℂ) (n : ℕ)
    (h : ∀ k, n < k → p.coeff k = 0) : p.natDegree ≤ n := by
  by_contra hn
  have hp : p ≠ 0 := by
    intro hp
    subst p
    exact hn (by simp)
  have hlt : n < p.natDegree := Nat.lt_of_not_ge hn
  have hzero : p.coeff p.natDegree = 0 := h p.natDegree hlt
  have hlead : p.leadingCoeff = 0 := by
    rw [← Polynomial.coeff_natDegree]
    exact hzero
  exact hp (Polynomial.leadingCoeff_eq_zero.mp hlead)

lemma prod_sub_eq_pow {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ℂ) (b : ι → ℂ) :
    (∏ i ∈ s, (x - b i)) = (-1 : ℂ) ^ s.card * ∏ i ∈ s, (b i - x) := by
  classical
  calc
    (∏ i ∈ s, (x - b i)) = ∏ i ∈ s, ((-1 : ℂ) * (b i - x)) := by
      apply Finset.prod_congr rfl
      intro i hi
      ring
    _ = (∏ i ∈ s, (-1 : ℂ)) * ∏ i ∈ s, (b i - x) := by
      rw [Finset.prod_mul_distrib]
    _ = (-1 : ℂ) ^ s.card * ∏ i ∈ s, (b i - x) := by
      simp

lemma prod_neg_add_eq_pow {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ℂ) (b : ι → ℂ) :
    (∏ i ∈ s, (-a - b i)) = (-1 : ℂ) ^ s.card * ∏ i ∈ s, (a + b i) := by
  classical
  calc
    (∏ i ∈ s, (-a - b i)) = ∏ i ∈ s, ((-1 : ℂ) * (a + b i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      ring
    _ = (∏ i ∈ s, (-1 : ℂ)) * ∏ i ∈ s, (a + b i) := by
      rw [Finset.prod_mul_distrib]
    _ = (-1 : ℂ) ^ s.card * ∏ i ∈ s, (a + b i) := by
      simp

lemma coeff_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Polynomial.coeff_add, ih]

lemma interpolate_eq {N : ℕ} (z : Fin (N + 1) → ℂ) (hz : Function.Injective z)
    (q : Polynomial ℂ) (hq : q.natDegree < N + 1) :
    q = ∑ j, Polynomial.C
        (q.eval (z j) / ∏ k ∈ Finset.univ.erase j, (z j - z k)) *
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (-z k))) := by
  classical
  let D : Fin (N + 1) → ℂ := fun j =>
    ∏ k ∈ Finset.univ.erase j, (z j - z k)
  let L : Fin (N + 1) → Polynomial ℂ := fun j =>
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (-z k))
  let p : Polynomial ℂ := ∑ j, Polynomial.C (q.eval (z j) / D j) * L j
  have hD (j : Fin (N + 1)) : D j ≠ 0 := by
    dsimp [D]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    apply sub_ne_zero.mpr
    intro h
    exact hne (hz h).symm
  have hLdeg (j : Fin (N + 1)) : (L j).natDegree = N := by
    dsimp [L]
    simpa using
      (natDegree_prod_X_add_C (Finset.univ.erase j) (fun k => -z k))
  have hqCoeff (k : ℕ) (hk : N < k) : q.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hpCoeff (k : ℕ) (hk : N < k) : p.coeff k = 0 := by
    dsimp [p]
    rw [coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_C_mul]
    have hzero : (L j).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [hLdeg j]
        exact hk)
    rw [hzero, mul_zero]
  have hddeg : (q - p).natDegree ≤ N := by
    apply natDegree_le_of_coeff_eq_zero
    intro k hk
    rw [Polynomial.coeff_sub, hqCoeff k hk, hpCoeff k hk, sub_zero]
  have hLself (l : Fin (N + 1)) : (L l).eval (z l) = D l := by
    simp only [L, D, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have hLzero (j l : Fin (N + 1)) (hjl : j ≠ l) : (L j).eval (z l) = 0 := by
    have hlmem : l ∈ Finset.univ.erase j := by
      simp [hjl.symm]
    simp only [L, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero hlmem (by simp)
  have hp_eval (l : Fin (N + 1)) : p.eval (z l) = q.eval (z l) := by
    calc
      p.eval (z l) = ∑ j, (q.eval (z j) / D j) * (L j).eval (z l) := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C]
      _ = q.eval (z l) := by
        rw [Finset.sum_eq_single l]
        · rw [hLself]
          exact div_mul_cancel₀ _ (hD l)
        · intro j hj hjl
          rw [hLzero j l hjl, mul_zero]
        · simp
  have hd_eval (l : Fin (N + 1)) : (q - p).eval (z l) = 0 := by
    simp [hp_eval l]
  have hdzero : q - p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (q - p) hz
    · intro l
      simpa only [Polynomial.eval_sub] using hd_eval l
    · simpa using Nat.lt_succ_of_le hddeg
  have hqp : q = p := sub_eq_zero.mp hdzero
  simpa [p, L, D] using hqp

end OpenMathHelpers

/-- The interpolation step in Astra's algebraic derivation of (10), related to
Kozlowski's `ecriture integrale Gustafsen` (Kozlowski, lines 5543–5565;
Astra, lines 615–619). -/
theorem gustafson_interpolation
    (N : ℕ) (A B : Fin (N + 2) → ℂ)
    (z : Fin (N + 1) → ℂ) (hz : Function.Injective z) :
    (∑ j, ((∏ r, (A r + z j)) - (-1 : ℂ)^N * ∏ r, (B r - z j)) /
      (∏ k ∈ Finset.univ.erase j, (z j - z k)) *
      (∏ k ∈ Finset.univ.erase j, (A 0 + z k))) =
      (∑ r, (A r + B r)) * (∏ j, (A 0 + z j)) - ∏ r, (A 0 + B r) := by
  classical
  let P : Polynomial ℂ :=
    ∏ r : Fin (N + 2), (Polynomial.X + Polynomial.C (A r))
  -- Astra's signed Q is the product with roots B r.
  let V : Polynomial ℂ :=
    ∏ r : Fin (N + 2), (Polynomial.X + Polynomial.C (-B r))
  let T : Polynomial ℂ :=
    ∏ j : Fin (N + 1), (Polynomial.X + Polynomial.C (-z j))
  let S : ℂ := ∑ r, (A r + B r)
  let q : Polynomial ℂ := P - V - Polynomial.C S * T
  -- Subtracting S times the nodal polynomial supplies the degree reduction
  -- while preserving all values at the interpolation nodes.
  let p : Polynomial ℂ := ∑ j, Polynomial.C
      (q.eval (z j) / ∏ k ∈ Finset.univ.erase j, (z j - z k)) *
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (-z k)))
  have hPdeg : P.natDegree = N + 2 := by
    simpa [P] using
      (OpenMathHelpers.natDegree_prod_X_add_C
        (Finset.univ : Finset (Fin (N + 2))) A)
  have hVdeg : V.natDegree = N + 2 := by
    simpa [V] using
      (OpenMathHelpers.natDegree_prod_X_add_C
        (Finset.univ : Finset (Fin (N + 2))) (fun r => -B r))
  have hTdeg : T.natDegree = N + 1 := by
    simpa [T] using
      (OpenMathHelpers.natDegree_prod_X_add_C
        (Finset.univ : Finset (Fin (N + 1))) (fun j => -z j))
  have hPtop : P.coeff (N + 2) = 1 := by
    simpa [P] using
      (OpenMathHelpers.coeff_prod_X_add_C_card
        (Finset.univ : Finset (Fin (N + 2))) A)
  have hVtop : V.coeff (N + 2) = 1 := by
    simpa [V] using
      (OpenMathHelpers.coeff_prod_X_add_C_card
        (Finset.univ : Finset (Fin (N + 2))) (fun r => -B r))
  have hTtop : T.coeff (N + 1) = 1 := by
    simpa [T] using
      (OpenMathHelpers.coeff_prod_X_add_C_card
        (Finset.univ : Finset (Fin (N + 1))) (fun j => -z j))
  have hPsecond : P.coeff (N + 1) = ∑ r, A r := by
    have h := OpenMathHelpers.coeff_prod_X_add_C_pred
      (Finset.univ : Finset (Fin (N + 2))) A Finset.univ_nonempty
    simpa [P] using h
  have hVsecond : V.coeff (N + 1) = -∑ r, B r := by
    have h := OpenMathHelpers.coeff_prod_X_add_C_pred
      (Finset.univ : Finset (Fin (N + 2))) (fun r => -B r) Finset.univ_nonempty
    simpa [V] using h
  have hqdeg : q.natDegree ≤ N := by
    apply OpenMathHelpers.natDegree_le_of_coeff_eq_zero
    intro k hk
    by_cases hkn : k = N + 1
    · subst k
      dsimp [q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hPsecond, hVsecond,
        Polynomial.coeff_C_mul, hTtop]
      dsimp [S]
      simp only [Finset.sum_add_distrib]
      ring
    · have hkge : N + 2 ≤ k := by omega
      by_cases hkm : k = N + 2
      · subst k
        have hTzero : T.coeff (N + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [hTdeg]
            omega)
        dsimp [q]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hPtop, hVtop,
          Polynomial.coeff_C_mul, hTzero]
        ring
      · have hkgt : N + 2 < k := by omega
        have hPzero : P.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [hPdeg]
            exact hkgt)
        have hVzero : V.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [hVdeg]
            exact hkgt)
        have hTzero : T.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [hTdeg]
            omega)
        dsimp [q]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hPzero, hVzero,
          Polynomial.coeff_C_mul, hTzero]
        ring
  -- Apply Astra's Lagrange interpolation step at the shared nodes.
  have hinterp : q = p := by
    simpa [p] using
      (OpenMathHelpers.interpolate_eq z hz q (by omega : q.natDegree < N + 1))
  have hTnode (j : Fin (N + 1)) : T.eval (z j) = 0 := by
    simp only [T, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hVz (j : Fin (N + 1)) :
      V.eval (z j) = (-1 : ℂ) ^ N * ∏ r, (B r - z j) := by
    calc
      V.eval (z j) = ∏ r, (z j - B r) := by
        simp only [V, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        apply Finset.prod_congr rfl
        intro r hr
        ring
      _ = (-1 : ℂ) ^ N * ∏ r, (B r - z j) := by
        have h := OpenMathHelpers.prod_sub_eq_pow
          (Finset.univ : Finset (Fin (N + 2))) (z j) B
        have hcard : (Finset.univ : Finset (Fin (N + 2))).card = N + 2 := by
          simp
        rw [hcard] at h
        have hsign : (-1 : ℂ) ^ (N + 2) = (-1 : ℂ) ^ N := by
          rw [pow_add]
          norm_num
        rw [hsign] at h
        exact h
  have hqeval (j : Fin (N + 1)) :
      q.eval (z j) =
        (∏ r, (A r + z j)) - (-1 : ℂ) ^ N * ∏ r, (B r - z j) := by
    have hPeval : P.eval (z j) = ∏ r, (A r + z j) := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      apply Finset.prod_congr rfl
      intro r hr
      exact add_comm _ _
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hPeval, hVz j, hTnode j]
    simp
  have hPneg : P.eval (-A 0) = 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (N + 2))) (by simp)
  have hVneg : V.eval (-A 0) = (-1 : ℂ) ^ N * ∏ r, (A 0 + B r) := by
    calc
      V.eval (-A 0) = ∏ r, (-A 0 - B r) := by
        simp only [V, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        apply Finset.prod_congr rfl
        intro r hr
        ring
      _ = (-1 : ℂ) ^ N * ∏ r, (A 0 + B r) := by
        have h := OpenMathHelpers.prod_neg_add_eq_pow
          (Finset.univ : Finset (Fin (N + 2))) (A 0) B
        have hcard : (Finset.univ : Finset (Fin (N + 2))).card = N + 2 := by
          simp
        rw [hcard] at h
        have hsign : (-1 : ℂ) ^ (N + 2) = (-1 : ℂ) ^ N := by
          rw [pow_add]
          norm_num
        rw [hsign] at h
        exact h
  have hTneg :
      T.eval (-A 0) = (-1 : ℂ) ^ (N + 1) * ∏ j, (A 0 + z j) := by
    calc
      T.eval (-A 0) = ∏ j, (-A 0 - z j) := by
        simp only [T, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        apply Finset.prod_congr rfl
        intro j hj
        ring
      _ = (-1 : ℂ) ^ (N + 1) * ∏ j, (A 0 + z j) := by
        have h := OpenMathHelpers.prod_neg_add_eq_pow
          (Finset.univ : Finset (Fin (N + 1))) (A 0) z
        have hcard : (Finset.univ : Finset (Fin (N + 1))).card = N + 1 := by
          simp
        rw [hcard] at h
        exact h
  have hLneg (j : Fin (N + 1)) :
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (-z k))).eval (-A 0) =
        (-1 : ℂ) ^ N * ∏ k ∈ Finset.univ.erase j, (A 0 + z k) := by
    calc
      (∏ k ∈ Finset.univ.erase j,
          (Polynomial.X + Polynomial.C (-z k))).eval (-A 0) =
          ∏ k ∈ Finset.univ.erase j, (-A 0 - z k) := by
        simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        apply Finset.prod_congr rfl
        intro k hk
        ring
      _ = (-1 : ℂ) ^ N * ∏ k ∈ Finset.univ.erase j, (A 0 + z k) := by
        have h := OpenMathHelpers.prod_neg_add_eq_pow
          (Finset.univ.erase j) (A 0) (fun k => z k)
        have hcard : (Finset.univ.erase j).card = N := by
          simp
        rw [hcard] at h
        exact h
  have hp_neg :
      p.eval (-A 0) = (-1 : ℂ) ^ N *
        (∑ j, ((∏ r, (A r + z j)) - (-1 : ℂ) ^ N * ∏ r, (B r - z j)) /
          (∏ k ∈ Finset.univ.erase j, (z j - z k)) *
          (∏ k ∈ Finset.univ.erase j, (A 0 + z k))) := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hLneg j, hqeval j]
    ring
  have hq_neg :
      q.eval (-A 0) = (-1 : ℂ) ^ N *
        (S * (∏ j, (A 0 + z j)) - ∏ r, (A 0 + B r)) := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hPneg, hVneg, hTneg, pow_succ]
    ring
  -- Evaluate the interpolated identity at the distinguished point −A 0.
  have heq : q.eval (-A 0) = p.eval (-A 0) :=
    congrArg (fun r : Polynomial ℂ => r.eval (-A 0)) hinterp
  rw [hq_neg, hp_neg] at heq
  have hs : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have hcancel := mul_left_cancel₀ hs heq
  simpa [S] using hcancel.symm
