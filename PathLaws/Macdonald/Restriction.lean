module

public import Mathlib.Algebra.MvPolynomial.Funext
public import PathLaws.Macdonald.RestrictionAux
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

/-! Zero-variable restriction and padding invariance for Macdonald polynomials. -/

@[expose] public section

open scoped BigOperators Classical

noncomputable section

namespace PathLaws.Macdonald
open KPZErgodicity.GridTail

namespace OpenMathHelpers

private lemma padPartition_apply_castLE (N M : ℕ) (hNM : N ≤ M)
    (lam : QPartition N) (i : Fin (N + 1)) :
    (padPartition N M lam).1
        (Fin.castLE (Nat.succ_le_succ hNM) i) = lam.1 i := by
  have hi : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
  simp [padPartition, hi]

private lemma padPartition_apply_of_le (N M : ℕ) (lam : QPartition N)
    (i : Fin (M + 1)) (hi : i.1 ≤ N) :
    (padPartition N M lam).1 i =
      lam.1 ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  simp [padPartition, hi]

private lemma padPartition_apply_eq_zero (N M : ℕ) (lam : QPartition N)
    (i : Fin (M + 1)) (hi : ¬i.1 ≤ N) :
    (padPartition N M lam).1 i = 0 := by
  simp [padPartition, hi]

private lemma pad_index_le (N M : ℕ) (lam : QPartition N)
    (i : Fin (M + 1))
    (j : Fin ((padPartition N M lam).1 i)) :
    i.1 ≤ N := by
  by_contra hi
  have hzero := padPartition_apply_eq_zero N M lam i hi
  have hj := j.isLt
  omega

/-- The cells of a padded partition are canonically the cells of the original partition. -/
private def padCellEquiv (N M : ℕ) (hNM : N ≤ M) (lam : QPartition N) :
    (Σ i : Fin (N + 1), Fin (lam.1 i)) ≃
      (Σ i : Fin (M + 1), Fin ((padPartition N M lam).1 i)) where
  toFun x :=
    ⟨Fin.castLE (Nat.succ_le_succ hNM) x.1,
      ⟨x.2.1, lt_of_lt_of_eq x.2.isLt
        (padPartition_apply_castLE N M hNM lam x.1).symm⟩⟩
  invFun x := by
    have hx : x.1.1 ≤ N := pad_index_le N M lam x.1 x.2
    exact ⟨⟨x.1.1, Nat.lt_succ_of_le hx⟩,
      ⟨x.2.1, lt_of_lt_of_eq x.2.isLt
        (padPartition_apply_of_le N M lam x.1 hx)⟩⟩
  left_inv := by
    rintro ⟨i, j⟩
    rfl
  right_inv := by
    rintro ⟨i, j⟩
    rfl

/-- Rows strictly below a given row, counted in the leg-length formula, are
unchanged by padding. -/
private lemma card_filter_pad_castLE (N M : ℕ) (hNM : N ≤ M)
    (lam : QPartition N) (i : Fin (N + 1)) (j : ℕ) :
    (Finset.univ.filter (fun k : Fin (M + 1) =>
      Fin.castLE (Nat.succ_le_succ hNM) i < k ∧
        j < (padPartition N M lam).1 k)).card =
    (Finset.univ.filter (fun k : Fin (N + 1) =>
      i < k ∧ j < lam.1 k)).card := by
  classical
  symm
  apply Finset.card_bij
    (fun k _ => Fin.castLE (Nat.succ_le_succ hNM) k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨hk.1, ?_⟩
    exact lt_of_lt_of_eq hk.2
      (padPartition_apply_castLE N M hNM lam k).symm
  · intro a ha b hb hab
    apply Fin.ext
    exact congrArg (fun z : Fin (M + 1) => z.val) hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hbN : b.1 ≤ N := by
      by_contra h
      have hzero := padPartition_apply_eq_zero N M lam b h
      have hb2 := hb.2
      omega
    refine ⟨⟨b.1, Nat.lt_succ_of_le hbN⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hb.1, ?_⟩
      exact lt_of_lt_of_eq hb.2
        (padPartition_apply_of_le N M lam b hbN)
    · apply Fin.ext
      rfl

private lemma prod_fin_sigma {R : Type*} [CommMonoid R] {N : ℕ} {b : Fin N → ℕ}
    (f : (i : Fin N) → Fin (b i) → R) :
    (∏ i, ∏ j, f i j) = ∏ x : (Σ i, Fin (b i)), f x.1 x.2 := by
  exact (Fintype.prod_sigma (fun x : (Σ i, Fin (b i)) => f x.1 x.2)).symm

end OpenMathHelpers
/-- Zero padding a partition preserves the arm-leg product of Macdonald VI (6.19). -/
theorem macdonaldB_padPartition (M N : ℕ) (hNM : N ≤ M)
    (q : QParameter) (t : TParameter) (lam : QPartition N) :
    macdonaldB M q t (padPartition N M lam) = macdonaldB N q t lam := by
  classical
  unfold macdonaldB
  simp only [← Fin.prod_univ_eq_prod_range]
  rw [OpenMathHelpers.prod_fin_sigma, OpenMathHelpers.prod_fin_sigma]
  symm
  -- Match cells before comparing their arm and leg lengths.
  apply Fintype.prod_equiv (OpenMathHelpers.padCellEquiv N M hNM lam)
  rintro ⟨i, j⟩
  simp [OpenMathHelpers.padCellEquiv,
    OpenMathHelpers.padPartition_apply_castLE N M hNM lam i]
  simp only [← OpenMathHelpers.card_filter_pad_castLE N M hNM lam i j.1]
  rfl

private theorem truncate_apply_castSucc {N : ℕ} (lam : QPartition (N + 1))
    (i : Fin (N + 1)) : (padPartition (N + 1) N lam).1 i = lam.1 i.castSucc :=
  OpenMathHelpers.padPartition_apply_of_le _ _ lam i (Nat.le_of_lt i.isLt)

-- In the empty strip, the two numerator factors are also the two denominator factors.
private theorem macdonaldPsi_truncate {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition (N + 1)) (h : Interlaces (padPartition (N + 1) N lam).1 lam.1) :
    macdonaldPsi q t (padPartition (N + 1) N lam).1 lam.1 h = 1 := by
  unfold macdonaldPsi
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  simp only [truncate_apply_castSucc]
  have hne (m : ℕ) :
      qPochhammerInf q ((t.1 : ℂ) *
        ((q.1 : ℂ) ^ m * (t.1 : ℂ) ^ (j.val - i.val))) /
      qPochhammerInf q ((q.1 : ℂ) *
        ((q.1 : ℂ) ^ m * (t.1 : ℂ) ^ (j.val - i.val))) ≠ 0 := by
    have hq : ‖(q.1 : ℂ)‖ = q.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    have ht : ‖(t.1 : ℂ)‖ = t.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    have hu : ‖(q.1 : ℂ) ^ m * (t.1 : ℂ) ^ (j.val - i.val)‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow, hq, ht]
      simpa only [mul_one] using
        mul_le_mul (pow_le_one₀ q.2.1.le q.2.2.le (n := m))
          (pow_le_one₀ t.2.1 t.2.2.le (n := j.val - i.val)) (pow_nonneg t.2.1 _) zero_le_one
    apply div_ne_zero <;> apply qPochhammerInf_ne_zero
    · rw [norm_mul, ht]
      exact (mul_le_of_le_one_right t.2.1 hu).trans_lt t.2.2
    · rw [norm_mul, hq]
      exact (mul_le_of_le_one_right q.2.1.le hu).trans_lt q.2.2
  exact div_self (mul_ne_zero (hne _) (hne _))

private theorem sum_castSucc_parts {N : ℕ} (lam : QPartition (N + 1)) :
    partitionSize lam = (∑ i : Fin (N + 1), lam.1 i.castSucc) + lam.1 (Fin.last (N + 1)) :=
  Fin.sum_univ_castSucc _

private theorem empty_strip_of_size_eq {N : ℕ} {mu : QPartition N} {lam : QPartition (N + 1)}
    (h : Interlaces mu.1 lam.1) (hsize : partitionSize mu = partitionSize lam) :
    mu = padPartition (N + 1) N lam ∧ lam.1 (Fin.last (N + 1)) = 0 := by
  have hle : partitionSize mu ≤ ∑ i : Fin (N + 1), lam.1 i.castSucc :=
    Finset.sum_le_sum fun i _ => (h i).1
  have htop := sum_castSucc_parts lam
  refine ⟨?_, by omega⟩
  apply Subtype.ext
  funext i
  rw [truncate_apply_castSucc]
  apply le_antisymm (h i).1
  by_contra! hlt
  have hsum : partitionSize mu < ∑ j : Fin (N + 1), lam.1 j.castSucc :=
    Finset.sum_lt_sum (fun j _ => (h j).1) ⟨i, Finset.mem_univ _, hlt⟩
  omega

private theorem eval_macdonaldPPoly_snoc_zero (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition (N + 1)) (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (Fin.snoc z 0) (macdonaldPPoly (N + 1) q t lam) =
      if lam.1 (Fin.last (N + 1)) = 0 then
        MvPolynomial.eval z (macdonaldPPoly N q t (padPartition (N + 1) N lam))
      else 0 := by
  rw [eval_macdonaldPPoly_branching]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  -- A positive exponent of the last variable kills the corresponding strip.
  rw [Finset.sum_eq_single_of_mem (partitionSize lam) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · let rows := (partitionsOfSize N (partitionSize lam)).filter (fun mu => Interlaces mu.1 lam.1)
    have hsame (mu : rows) : mu.1 = padPartition (N + 1) N lam ∧
        lam.1 (Fin.last (N + 1)) = 0 :=
      empty_strip_of_size_eq (Finset.mem_filter.mp mu.2).2
        (mem_partitionsOfSize.mp (Finset.mem_filter.mp mu.2).1)
    by_cases hlast : lam.1 (Fin.last (N + 1)) = 0
    · -- The empty strip survives with weight one.
      let mu := padPartition (N + 1) N lam
      have hsize : partitionSize mu = partitionSize lam := by
        simp only [mu, partitionSize, truncate_apply_castSucc,
          Fin.sum_univ_castSucc (f := lam.1), hlast, add_zero]
      have hinter : Interlaces mu.1 lam.1 := fun i => by
        rw [show mu.1 i = lam.1 i.castSucc from truncate_apply_castSucc lam i]
        exact ⟨le_rfl, lam.2 (show i.castSucc ≤ i.succ from Nat.le_succ _)⟩
      let a : rows := ⟨mu, Finset.mem_filter.mpr ⟨mem_partitionsOfSize.mpr hsize, hinter⟩⟩
      rw [ite_eq_left hlast, Finset.sum_eq_single_of_mem a (Finset.mem_attach rows a)]
      · change _ * (0 : ℂ) ^ (partitionSize lam - partitionSize mu) *
          macdonaldPsi q t mu.1 lam.1 hinter = _
        rw [hsize, Nat.sub_self, pow_zero, macdonaldPsi_truncate, mul_one, mul_one]
      · intro b _ hne
        exact (hne (Subtype.ext (hsame b).1)).elim
    · rw [ite_eq_right hlast]
      exact Finset.sum_eq_zero fun mu _ => (hlast (hsame mu).2).elim
  · intro d hd hne
    apply Finset.sum_eq_zero
    intro mu _
    have hsize := mem_partitionsOfSize.mp (Finset.mem_filter.mp mu.2).1
    have hlt : d < partitionSize lam := by
      have hd' := Finset.mem_range.mp hd
      omega
    simp only [hsize, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)), mul_zero, zero_mul]

private def extendByZero {N : ℕ} (M : ℕ) (z : Fin (N + 1) → ℂ) (i : Fin (M + 1)) : ℂ :=
  if h : i.val < N + 1 then z ⟨i.val, h⟩ else 0

private theorem eval_restrictVariables {N : ℕ} (M : ℕ) (z : Fin (N + 1) → ℂ)
    (p : MvPolynomial (Fin (M + 1)) ℂ) :
    MvPolynomial.eval z (restrictVariables ℂ M N p) = MvPolynomial.eval (extendByZero M z) p := by
  simp only [restrictVariables, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
  apply congrArg (fun w => MvPolynomial.aeval w p)
  funext i
  by_cases hi : i.val < N + 1
  · simp only [extendByZero, dite_eq_left hi, MvPolynomial.aeval_X]
  · simp only [extendByZero, dite_eq_right hi, map_zero]

private theorem extendByZero_succ {N M : ℕ} (hNM : N ≤ M) (z : Fin (N + 1) → ℂ) :
    extendByZero (M + 1) z = Fin.snoc (extendByZero M z) 0 := by
  funext i
  induction i using Fin.lastCases with
  | last =>
      rw [Fin.snoc_last]
      exact dite_eq_right (by change ¬ M + 1 < N + 1; omega)
  | cast i => rw [Fin.snoc_castSucc]; rfl

private theorem eval_macdonaldPPoly_extendByZero (N M : ℕ) (hNM : N ≤ M)
    (q : QParameter) (t : TParameter) (lam : QPartition M) (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (extendByZero M z) (macdonaldPPoly M q t lam) =
      if ∀ i : Fin (M + 1), N < i.val → lam.1 i = 0 then
        MvPolynomial.eval z (macdonaldPPoly N q t (padPartition M N lam))
      else 0 := by
  induction M, hNM using Nat.le_induction with
  | base =>
      have hz : extendByZero N z = z := by
        funext i
        exact dite_eq_left i.isLt
      have hlam : padPartition N N lam = lam := by
        apply Subtype.ext
        funext i
        exact OpenMathHelpers.padPartition_apply_of_le N N lam i (Nat.le_of_lt_succ i.isLt)
      rw [hz, ite_eq_left (fun i hi => (Nat.not_lt_of_ge (Nat.le_of_lt_succ i.isLt) hi).elim), hlam]
  | succ M hNM ih =>
      -- Remove the final variable, then restrict the remaining lower polynomial.
      rw [extendByZero_succ hNM, eval_macdonaldPPoly_snoc_zero]
      have hcut : (∀ i : Fin (M + 2), N < i.val → lam.1 i = 0) ↔
          lam.1 (Fin.last (M + 1)) = 0 ∧
          ∀ i : Fin (M + 1), N < i.val → (padPartition (M + 1) M lam).1 i = 0 := by
        simp only [truncate_apply_castSucc]
        constructor
        · intro h
          exact ⟨h (Fin.last (M + 1)) (show N < M + 1 by omega), fun i hi => h i.castSucc hi⟩
        · rintro ⟨hlast, h⟩ i
          induction i using Fin.lastCases with
          | last => exact fun _ => hlast
          | cast i => exact h i
      have hpad : padPartition M N (padPartition (M + 1) M lam) =
          padPartition (M + 1) N lam := by
        apply Subtype.ext
        funext i
        have hi : i.val ≤ M := (Nat.le_of_lt_succ i.isLt).trans hNM
        rw [OpenMathHelpers.padPartition_apply_of_le M N _ i hi, truncate_apply_castSucc]
        exact (OpenMathHelpers.padPartition_apply_of_le (M + 1) N lam i
          (hi.trans (Nat.le_succ _))).symm
      by_cases hlast : lam.1 (Fin.last (M + 1)) = 0
      · rw [ite_eq_left hlast, ih, hpad]
        simp only [hcut, hlast, true_and]
      · simp only [hcut, hlast, false_and, ite_false]

/-- The zero-variable restriction of Borodin–Corwin `MacSymFnSec` from the
tableau sum in `7.13'`. A nonzero discarded part makes the polynomial vanish. -/
theorem restrictVariables_macdonaldPPoly (M N : ℕ) (hNM : N ≤ M)
    (q : QParameter) (t : TParameter) (lam : QPartition M) :
    restrictVariables ℂ M N (macdonaldPPoly M q t lam) =
      if ∀ i : Fin (M + 1), N < i.val → lam.1 i = 0 then
        macdonaldPPoly N q t (padPartition M N lam)
      else 0 := by
  apply MvPolynomial.funext
  intro z
  rw [eval_restrictVariables, eval_macdonaldPPoly_extendByZero N M hNM]
  split_ifs
  · rfl
  · exact (map_zero _).symm

end PathLaws.Macdonald
