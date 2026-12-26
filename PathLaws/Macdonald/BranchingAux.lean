module

public import PathLaws.Macdonald.Givental
public import PathLaws.Macdonald.EigenbasisAux
import all PathLaws.Macdonald.Givental
import all PathLaws.Macdonald.RestrictionAux
import all PathLaws.Macdonald.EigenbasisAux
import all PathLaws.Macdonald.DifferenceTriangular
public import Mathlib.RingTheory.MvPolynomial

/-! Coefficients of the tableau formula and the first difference operator of Borodin–Corwin. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open MvPolynomial DifferenceTriangular
open scoped BigOperators Classical

noncomputable section

private theorem entry_le_top {N : ℕ} {lam : QPartition N} (a : Tableau lam)
    (k : Fin (N + 1)) (i : Fin (k.val + 1)) : entry a.1 k i ≤ lam.1 ⟨i.val, by omega⟩ := by
  have h := entry_le_later a k.val N (by omega) le_rfl (i := i.val) (by omega)
  change entry a.1 k i ≤ entry a.1 (Fin.last N) ⟨i.val, by dsimp; omega⟩ at h
  rwa [entry_last] at h

private theorem sum_tableauDegree {N : ℕ} {lam : QPartition N} (a : Tableau lam)
    (k : Fin (N + 1)) :
    (∑ i : Fin (k.val + 1), tableauDegree a ⟨i.val, by omega⟩) =
      ∑ i : Fin (k.val + 1), entry a.1 k i := by
  -- Successive strip sizes telescope because interlacing makes the row sizes increase.
  induction k using Fin.induction with
  | zero =>
    change (∑ i : Fin 1, tableauDegree a ⟨i.val, by omega⟩) = _
    rw [Fin.sum_univ_one]
    change tableauDegree a 0 = _
    unfold tableauDegree
    exact (congrArg (_ - ·) (Finset.sum_eq_zero fun i _ => Fin.elim0 i)).trans (Nat.sub_zero _)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (k.val + 1), tableauDegree a ⟨i.val, by omega⟩) + tableauDegree a k.succ = _
    rw [show (∑ i : Fin (k.val + 1), tableauDegree a ⟨i.val, by omega⟩) = _
      from ih, tableauDegree]
    exact Nat.add_sub_of_le (interlaces_sum_le (tableau_interlaces a k))

private def initialRows {N : ℕ} (lam : QPartition N) : ArrayFor lam := fun ⟨k, i⟩ =>
  ⟨lam.1 ⟨i.val, by omega⟩,
    Nat.lt_succ_of_le (lam.2 (Fin.zero_le _))⟩

private theorem entry_initialRows {N : ℕ} (lam : QPartition N)
    (k : Fin (N + 1)) (i : Fin (k.val + 1)) :
    entry (initialRows lam) k i = lam.1 ⟨i.val, by omega⟩ := by
  by_cases h : k.val < N <;> simp [entry, initialRows, h]

private def initialTableau {N : ℕ} (lam : QPartition N) : Tableau lam :=
  ⟨initialRows lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    intro k i
    simp only [entry_initialRows]
    exact ⟨le_rfl, lam.2 (by change i.val ≤ i.val + 1; omega)⟩⟩⟩

private theorem degree_initialRows {N : ℕ} (lam : QPartition N) :
    tableauDegree (initialTableau lam) = lam.1 := by
  funext k
  unfold tableauDegree
  simp only [initialTableau, entry_initialRows]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.eta, Nat.add_sub_cancel_left]

private theorem eq_initialRows {N : ℕ} {lam : QPartition N} (a : Tableau lam)
    (hdegree : tableauDegree a = lam.1) :
    a.1 = initialRows lam := by
  -- If all exponents are the ordered parts of λ, every row attains its upper bound.
  funext x
  obtain ⟨k, i⟩ := x
  let K := k.castSucc
  have hsum : (∑ j : Fin (K.val + 1), entry a.1 K j) =
      ∑ j : Fin (K.val + 1), lam.1 ⟨j.val, by omega⟩ := by
    rw [← sum_tableauDegree a K, hdegree]
  have hle (j : Fin (K.val + 1)) : entry a.1 K j ≤ lam.1 ⟨j.val, by omega⟩ :=
    entry_le_top a K j
  have hentry := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)
  exact Fin.ext (by simpa only [K, entry_castSucc, initialRows] using hentry)

private theorem psi_factor_ne (q : QParameter) (t : TParameter) {u : ℂ}
    (hu : ‖u‖ ≤ 1) :
    qPochhammerInf q ((t.1 : ℂ) * u) / qPochhammerInf q ((q.1 : ℂ) * u) ≠ 0 := by
  apply div_ne_zero <;> apply qPochhammerInf_ne_zero
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_right t.2.1 hu).trans_lt t.2.2
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact (mul_le_of_le_one_right q.2.1.le hu).trans_lt q.2.2

private theorem psi_arg_bound (q : QParameter) (t : TParameter) (m n : ℕ) :
    ‖(q.1 : ℂ) ^ m * (t.1 : ℂ) ^ n‖ ≤ 1 := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1,
    abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_right (pow_nonneg q.2.1.le _) (pow_le_one₀ t.2.1 t.2.2.le)).trans
    (pow_le_one₀ q.2.1.le q.2.2.le)

private theorem psi_initialRows {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition N) (k : Fin N) :
    macdonaldPsi q t (entry (initialRows lam) k.castSucc) (entry (initialRows lam) k.succ)
      (tableau_interlaces (initialTableau lam) k) = 1 := by
  -- Along these rows each numerator factor equals the corresponding denominator factor.
  unfold macdonaldPsi
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  simp only [entry_initialRows, Fin.val_castSucc]
  exact div_self (mul_ne_zero (psi_factor_ne q t (psi_arg_bound q t _ _))
    (psi_factor_ne q t (psi_arg_bound q t _ _)))

private theorem coeff_macdonaldPPoly {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition N) (m : Fin (N + 1) →₀ ℕ) :
    (macdonaldPPoly N q t lam).coeff m =
      ∑ a ∈ (tableaux lam).attach,
        if Finsupp.equivFunOnFinite.symm (tableauDegree a) = m then tableauWeight q t a else 0 :=
  (MvPolynomial.coeff_sum _ _ _).trans (Finset.sum_congr rfl fun a _ =>
    MvPolynomial.coeff_monomial m (Finsupp.equivFunOnFinite.symm (tableauDegree a))
      (tableauWeight q t a))

/-- The ordered monomial with exponent vector λ has coefficient one in
Borodin–Corwin `7.13'`, using the weight from `piereFormPsi`. -/
theorem macdonaldPPoly_coeff_partition (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    (macdonaldPPoly N q t lam).coeff (Finsupp.equivFunOnFinite.symm lam.1) = 1 := by
  classical
  let T := initialTableau lam
  rw [coeff_macdonaldPPoly, Finset.sum_eq_single T]
  · -- Only the tableau formed by the successive prefixes contributes, with weight one.
    simp only [T, degree_initialRows, ite_true, tableauWeight]
    exact Finset.prod_eq_one fun k _ => psi_initialRows q t lam k
  · intro a _ ha
    rw [ite_eq_right]
    intro he
    exact ha (Subtype.ext (eq_initialRows a
      (Finsupp.equivFunOnFinite.symm.injective he)))
  · exact fun h => (h (Finset.mem_attach (tableaux lam) T)).elim

/-- In the tableau expansion of Borodin–Corwin `7.13'`, a supported exponent
vector has every prefix sum bounded by the corresponding prefix of λ. -/
theorem macdonaldPPoly_prefix_le_of_coeff_ne_zero (N : ℕ) (q : QParameter)
    (t : TParameter) (lam : QPartition N) (m : Fin (N + 1) →₀ ℕ)
    (hm : (macdonaldPPoly N q t lam).coeff m ≠ 0) (k : Fin (N + 1)) :
    (∑ i : Fin (k.val + 1), m ⟨i.val, by omega⟩) ≤
      ∑ i : Fin (k.val + 1), lam.1 ⟨i.val, by omega⟩ := by
  classical
  rw [coeff_macdonaldPPoly] at hm
  -- A nonzero coefficient is realized by at least one tableau.
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hdegree : Finsupp.equivFunOnFinite.symm (tableauDegree a) = m := by
    by_contra h
    exact ha (by simp [h])
  calc
    _ = ∑ i : Fin (k.val + 1), entry a.1 k i := by
      rw [← hdegree, Finsupp.coe_equivFunOnFinite_symm, sum_tableauDegree a]
    _ ≤ _ := Finset.sum_le_sum fun i _ => entry_le_top a k i

private theorem sum_prefix {N : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin (N + 1) → A) (k : Fin (N + 1)) :
    (∑ i ∈ Finset.univ.filter (· ≤ k), f i) =
      ∑ j : Fin (k.val + 1), f ⟨j.val, by omega⟩ := by
  have hk : (Fin.last k.val).castLE (by omega : k.val + 1 ≤ N + 1) = k := rfl
  rw [Finset.filter_ge_eq_Iic, ← hk, Fin.sum_Iic_castLE]
  have hu : Finset.Iic (Fin.last k.val) = Finset.univ := by ext i; simp [Fin.le_last]
  rw [hu]
  rfl

private lemma monic_symmetric {n : ℕ} {lam : QPartition n} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : IsMacdonaldMonic lam f) :
    f.IsSymmetric := by
  obtain ⟨a, rfl⟩ := hf
  intro e
  have h (mu : QPartition n) := msymm_isSymmetric (Fin (n + 1)) ℂ (toNatPartition mu) e
  simp only [map_add, map_sum, map_smul, h]

/-- The tableau coefficients of Borodin–Corwin `7.13'` give the monic
triangular expansion of `MacSymFnSec` exactly when the tableau sum is symmetric.
The proof shares the expansion lemma with `macdonaldDifference_monomial_triangular`. -/
theorem isMacdonaldMonic_macdonaldPPoly_iff (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    IsMacdonaldMonic lam (macdonaldPPoly N q t lam) ↔
      (macdonaldPPoly N q t lam).IsSymmetric := by
  constructor
  · exact monic_symmetric
  · intro hs
    -- Homogeneity and the prefix bounds fit the existing monomial expansion.
    let P := macdonaldPPoly N q t lam
    have hsize (a : Fin (N + 1) →₀ ℕ) (ha : a ∈ P.support) :
        ∑ i, a i = partitionSize lam := by
      rw [← OpenMathHelpers.weight_one_eq_sum]
      exact macdonaldPPoly_isHomogeneous N q t lam (mem_support_iff.mp ha)
    have hpre (a : Fin (N + 1) →₀ ℕ) (ha : a ∈ P.support) (k : Fin (N + 1)) :
        weight (prefixWeight k) a ≤ weight (prefixWeight k) (exp lam) := by
      rw [weight_prefix, weight_prefix, sum_prefix (fun i => a i), sum_prefix]
      simpa only [exp, Finsupp.coe_equivFunOnFinite_symm] using
        macdonaldPPoly_prefix_le_of_coeff_ne_zero N q t lam a
          (mem_support_iff.mp ha) k
    have hexp := expansion P hs lam hsize hpre
    refine ⟨fun mu => P.coeff (exp mu), ?_⟩
    simpa only [P, exp, macdonaldPPoly_coeff_partition, one_smul] using hexp

private theorem macdonaldPPoly_one_variable (q : QParameter) (t : TParameter)
    (lam : QPartition 0) : macdonaldPPoly 0 q t lam = X 0 ^ lam.1 0 := by
  -- In one variable, the homogeneous degree and the leading coefficient fix the polynomial.
  rw [X_pow_eq_monomial, show Finsupp.single 0 (lam.1 0) = exp lam by
    ext i; simp [Fin.eq_zero i, exp]]
  ext a
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ macdonaldPPoly_coeff_partition 0 q t lam
  · by_contra hn
    have hd := macdonaldPPoly_isHomogeneous 0 q t lam hn
    rw [OpenMathHelpers.weight_one_eq_sum] at hd
    apply h
    ext i
    simpa [Fin.eq_zero i, exp, partitionSize] using hd.symm

/-- Borodin–Corwin `7.13'`, `MacSymFnSec` and `prop5` in one variable.
There is only one tableau, and the difference operator rescales its variable. -/
theorem macdonaldPPoly_monic_eigen_rank_one (q : QParameter) (t : TParameter)
    (lam : QPartition 0) :
    IsMacdonaldMonic lam (macdonaldPPoly 0 q t lam) ∧
      IsMacdonaldEigenpolynomial q t lam (macdonaldPPoly 0 q t lam) := by
  constructor
  · apply (isMacdonaldMonic_macdonaldPPoly_iff 0 q t lam).mpr
    intro e
    rw [macdonaldPPoly_one_variable, map_pow, rename_X,
      show e 0 = 0 from Fin.eq_zero _]
  · intro r
    have hr : r = 0 := Fin.eq_zero _
    subst r
    rw [macdonaldPPoly_one_variable, numerator_eq]
    simp [Finset.powersetCard_one, macdonaldDifferenceDenominator,
      macdonaldDifferenceEigenvalue, shift, ← C_mul', mul_pow]

/-- For the monic expansion in Borodin–Corwin `MacSymFnSec`, each monomial
has all exponents at least the smallest part. This follows from dominance. -/
theorem coeff_eq_zero_of_lt_last_of_isMacdonaldMonic (N : ℕ) (lam : QPartition (N + 1))
    {f : MvPolynomial (Fin (N + 2)) ℂ} (hf : IsMacdonaldMonic lam f)
    (a : Fin (N + 2) →₀ ℕ) (i : Fin (N + 2)) (hi : a i < lam.1 (Fin.last (N + 1))) :
    f.coeff a = 0 := by
  obtain ⟨c, rfl⟩ := hf
  have hz (mu : QPartition (N + 1)) (hle : lam.1 (Fin.last (N + 1)) ≤ mu.1 (Fin.last (N + 1))) :
      (msymm (Fin (N + 2)) ℂ (toNatPartition mu)).coeff a = 0 := by
    rw [coeff_m, ite_eq_right]
    intro h
    obtain ⟨e, he⟩ := OpenMathHelpers.exists_equiv_comp_of_nzParts_eq h.symm
    exact (not_le_of_gt hi) ((hle.trans (mu.2 (Fin.le_last (e i)))).trans_eq (he i).symm)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz lam le_rfl, zero_add, coeff_sum]
  apply Finset.sum_eq_zero
  intro mu hmu
  -- At equal total size the penultimate dominance inequality reverses on the last part.
  have hd := (Finset.mem_filter.mp hmu).2
  have hp := hd.2.2 (Fin.last N).castSucc
  rw [sum_prefix, sum_prefix] at hp
  change (∑ i : Fin (N + 1), mu.1 i.castSucc) ≤ ∑ i : Fin (N + 1), lam.1 i.castSucc at hp
  have hs := hd.1
  simp only [partitionSize, Fin.sum_univ_castSucc (n := N + 1)] at hs
  rw [coeff_smul, hz mu (by omega), smul_zero]

private lemma continuous_tableau_eval {n : ℕ} (q : QParameter) (lam : QPartition n) (x : Fin (n + 1) → ℂ) :
    Continuous fun t => eval x (macdonaldPPoly n q t lam) := by
  -- The q-products in every denominator stay inside the open unit disk.
  let u (a b : ℕ) (t : TParameter) := (q.1 : ℂ) ^ a * (t.1 : ℂ) ^ b
  have hu (a b : ℕ) (t : TParameter) : ‖u a b t‖ ≤ 1 := psi_arg_bound q t a b
  have hc (a b : ℕ) : Continuous fun t : TParameter =>
      qPochhammerInf q ((t.1 : ℂ) * u a b t) / qPochhammerInf q ((q.1 : ℂ) * u a b t) := by
    have h : Continuous (u a b) := by unfold u; fun_prop
    refine ((continuous_qPochhammerInf q).comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul h)).div
      ((continuous_qPochhammerInf q).comp (continuous_const.mul h)) fun t => ?_
    intro hz
    apply psi_factor_ne q t (hu a b t)
    rw [show qPochhammerInf q ((q.1 : ℂ) * u a b t) = 0 from hz, div_zero]
  simp only [macdonaldPPoly, map_sum, eval_monomial]
  apply continuous_finsetSum
  intro T _
  refine Continuous.mul ?_ continuous_const
  apply continuous_finsetProd
  intro k _
  unfold macdonaldPsi
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact ((hc _ _).mul (hc _ _)).div ((hc _ _).mul (hc _ _)) fun t =>
    mul_ne_zero (psi_factor_ne q t (hu _ _ t)) (psi_factor_ne q t (hu _ _ t))

open Finset EigenbasisAux

/-- Splitting the first operator in Borodin–Corwin `difopSEC` at its last variable.
After clearing the new cross factors, the lower operator acts both before and
after multiplication by the generating polynomial for elementary symmetric functions. -/
theorem differenceAction_one_snoc {n : ℕ} {F : Type*} [Field F] (q t z : F)
    (f : (Fin (n + 1) → F) → F) (x : Fin n → F) (hz : ∀ i, x i ≠ z) :
    let g := fun y => f (Fin.snoc y z)
    let E := fun (w : F) (y : Fin n → F) => ∏ i, (y i - w)
    (q - 1) * E z x * differenceAction q t 1 f (Fin.snoc x z) =
      (q - t) * E z x * differenceAction q t 1 g x +
      (t - 1) * differenceAction q t 1 (fun y => E z y * g y) x +
      (q - 1) * E (t * z) x * f (Fin.snoc x (q * z)) := by
  intro g E
  -- Shifting an old coordinate changes only one factor of E.
  have hE (i : Fin n) : (q - 1) * E z x * pairWeight t (x i) z =
      (q - t) * E z x + (t - 1) * E z (scale q {i} x) := by
    have hp : E z (scale q {i} x) = (q * x i - z) * ∏ j ∈ univ.erase i, (x j - z) := by
      unfold E
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [scale]
      · exact prod_congr rfl fun j hj => by simp [scale, ne_of_mem_erase hj]
    rw [hp, show E z x = _ from (mul_prod_erase _ (fun j => x j - z) (mem_univ i)).symm]
    unfold pairWeight
    field_simp [sub_ne_zero.mpr (hz i)]
    ring
  rw [differenceAction_one, differenceAction_one, differenceAction_one,
    Fin.sum_univ_castSucc, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    have hs : scale q {i.castSucc} (Fin.snoc x z) = Fin.snoc (scale q {i} x) z := by
      funext j
      induction j using Fin.lastCases <;> simp [scale, (Fin.castSucc_ne_last i).symm]
    have hw : subsetWeight t {i.castSucc} (Fin.snoc x z) =
        subsetWeight t {i} x * pairWeight t (x i) z := by
      simp only [subsetWeight, Fin.prod_univ_castSucc (n := n), Fin.snoc_castSucc,
        Fin.snoc_last, mem_singleton, (Fin.castSucc_ne_last i).symm, Fin.castSucc_inj,
        not_false_eq_true, and_true, false_and, ite_false, prod_const_one, mul_one,
        prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    rw [hs, hw]
    unfold g
    linear_combination subsetWeight t {i} x * f (Fin.snoc (scale q {i} x) z) * hE i
  · -- The last shift replaces each factor xᵢ − z by xᵢ − tz.
    have hs : scale q {Fin.last n} (Fin.snoc x z) = Fin.snoc x (q * z) := by
      funext j
      induction j using Fin.lastCases <;> simp [scale]
    have hw : E z x * subsetWeight t {Fin.last n} (Fin.snoc x z) = E (t * z) x := by
      simp only [subsetWeight, Fin.prod_univ_castSucc (n := n), Fin.snoc_castSucc,
        Fin.snoc_last, mem_singleton, Fin.castSucc_ne_last, not_false_eq_true,
        and_true, not_true_eq_false, and_false, ite_false, ite_true, prod_const_one, mul_one,
        one_mul, E, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      unfold pairWeight
      field_simp [sub_ne_zero.mpr (hz i).symm]
      ring
    rw [hs, ← mul_assoc, mul_assoc (q - 1), hw]

end

end PathLaws.Macdonald
