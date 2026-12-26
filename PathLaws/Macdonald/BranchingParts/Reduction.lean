module

public import PathLaws.Macdonald.Eigenbasis
public import PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.Eigenbasis
import all PathLaws.Macdonald.PowerSumOrthogonalityAux
import PathLaws.Macdonald.Restriction
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.DifferenceTriangular
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Topology.UniformSpace.Uniformizable

/-! Reduction of the tableau identification to the first
difference equation of Borodin–Corwin `prop5`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

/-- The cleared equation in Borodin–Corwin `difopSEC` can be tested on distinct
nonzero complex coordinates, even before symmetry of the input is known. -/
theorem macdonaldDifferenceNumerator_eq_iff {N : ℕ} (q : QParameter) (t : TParameter) (r : ℕ)
    (f g : MvPolynomial (Fin (N + 1)) ℂ) :
    macdonaldDifferenceNumerator N q t r f = macdonaldDifferenceDenominator N * g ↔
    ∀ x : Fin (N + 1) → ℂ, Function.Injective x → (∀ i, x i ≠ 0) →
      differenceAction (q.1 : ℂ) (t.1 : ℂ) r (fun y => eval y f) x = eval x g := by
  constructor
  · intro h x hx _
    exact (eval_quotient q t r h x hx).symm
  intro h
  apply eval_on_distinct
  intro x hx hx₀
  rw [DifferenceTriangular.numerator_eq, map_sum, map_mul, ← h x hx hx₀, differenceAction, mul_sum]
  apply sum_congr rfl
  intro I _
  rw [map_mul, ← mul_assoc]
  congr 1
  · -- Restore the diagonal ones, then cancel the denominator for each ordered pair.
    simp only [macdonaldDifferenceDenominator, map_prod, map_sub, eval_X, subsetWeight,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← prod_erase univ (a := i) (by simp), ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hn := sub_ne_zero.mpr (hx.ne (ne_of_mem_erase hj).symm)
    by_cases he : i ∈ I ∧ j ∉ I <;> simp [DifferenceTriangular.factor, he, pairWeight, mul_div_cancel₀ _ hn]
  · rw [DifferenceTriangular.shift, ← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
    apply congrArg (fun y => aeval y f)
    funext i
    by_cases hi : i ∈ I <;> simp [scale, hi]

variable {n : ℕ}

open DifferenceTriangular
local notation "V" => Fin (n + 1)
local notation "E" => (Fin (n + 1) →₀ ℕ)
local notation "P" => MvPolynomial (Fin (n + 1)) ℂ

private lemma monic_coeff (lam : QPartition n) {f : P} (hm : IsMacdonaldMonic lam f) :
    f.coeff (exp lam) = 1 := by
  -- Only λ itself can contribute. Sorted rows in the same orbit agree.
  obtain ⟨c, rfl⟩ := hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_m, ite_eq_left rfl, coeff_sum,
    add_eq_left]
  apply sum_eq_zero
  intro mu hmu
  rw [coeff_smul, coeff_m, ite_eq_right, smul_zero]
  intro he
  exact (mem_filter.mp hmu).2.2.1 (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective
    (sorted_parts_unique mu.2 lam.2 he.symm)))

-- The first diagonal polynomial also makes sense on unsorted exponent vectors.
private def firstSymbol (q : QParameter) (a : E) : Polynomial ℂ :=
  diagonalPolynomial fun i => (q.1 : ℂ) ^ a i

private lemma firstSymbol_injective (q : QParameter) :
    Function.Injective (firstSymbol (n := n) q) := by
  intro a b h
  ext i
  apply (pow_right_strictAnti₀ q.2.1 q.2.2).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow] using congrFun (diagonalPolynomial_injective h) i

private lemma maximal_weight_eigenvalue (q : QParameter) (t : TParameter)
    (c : ℂ) (f : P) (hf : f ≠ 0)
    (he : macdonaldDifferenceNumerator n q t 1 f = macdonaldDifferenceDenominator n * (c • f)) :
    ∃ a ∈ f.support, (firstSymbol q a).eval (t.1 : ℂ) = c := by
  -- Retain every term of maximal staircase weight, without sorting its exponents.
  let w := staircase (n := n)
  obtain ⟨a, ha, hmax⟩ := exists_max_image f.support (weight w)
    (MvPolynomial.support_nonempty.mpr hf)
  let d := weight w a
  let L := weightLift (weight w)
  let D := (L (macdonaldDifferenceDenominator n)).coeff (pairDegree w)
  have hD : D ≠ 0 := by
    unfold D L
    rw [← denominator_degree, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    intro hz
    apply macdonaldDifferenceDenominator_ne_zero n
    ext b
    simpa [hz] using (coeff_coeff_weightLift (weight w) (macdonaldDifferenceDenominator n)
      (weight w b) b).symm
  have hb (I : Finset V) : (L (shift (q.1 : ℂ) I f)).natDegree ≤ d := by
    apply (natDegree_weightLift_le ..).mpr
    intro b hb
    rw [mem_support_iff, coeff_shift] at hb
    exact hmax b (mem_support_iff.mpr (right_ne_zero_of_mul hb))
  -- At this weight each cross factor contributes its leading term.
  have htop : (L (macdonaldDifferenceNumerator n q t 1 f)).coeff (pairDegree w + d) =
      D * ∑ i : V, C ((t.1 : ℂ) ^ w i) * (L (shift (q.1 : ℂ) {i} f)).coeff d := by
    rw [numerator_eq, powersetCard_one, sum_map, map_sum, Polynomial.finsetSum_coeff, mul_sum]
    apply sum_congr rfl
    intro i _
    change (L (factorProduct (t.1 : ℂ) {i} * shift (q.1 : ℂ) {i} f)).coeff _ = _
    rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
      (factorProduct_bound w _ _).1 (hb _), strict_top_product]
    simp only [sum_singleton, card_singleton, Nat.sub_self, mul_zero, Nat.zero_div, Nat.sub_zero]
    rw [mul_comm (C _), mul_assoc]
  have hcf : (L (c • f)).natDegree ≤ d := by
    rw [map_smul]
    exact (Polynomial.natDegree_smul_le _ _).trans ((natDegree_weightLift_le ..).mpr hmax)
  rw [he, map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le (denominator_degree w).le hcf]
    at htop
  -- The denominator cancels before we select the individual coefficient.
  have h := congrArg (fun g : P => g.coeff a) (mul_left_cancel₀ hD htop.symm)
  simp only [L, d, coeff_sum, coeff_C_mul, coeff_coeff_weightLift, ite_true, coeff_shift,
    sum_singleton, coeff_smul, smul_eq_mul, ← mul_assoc, ← sum_mul] at h
  refine ⟨a, ha, ?_⟩
  simpa only [firstSymbol, diagonalPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, w, staircase, mul_comm] using
      mul_right_cancel₀ (mem_support_iff.mp ha) h

private lemma dense_firstSymbol (q : QParameter) (lam : QPartition n) :
    Dense {t : TParameter | ∀ a : E,
      (firstSymbol q a).eval (t.1 : ℂ) = macdonaldDifferenceEigenvalue n q t 1 lam →
        a = exp lam} := by
  -- Distinct exponent tuples have distinct first eigenvalues as polynomials in t.
  let bad (a : {a : E // a ≠ exp lam}) := (fun t : TParameter => (t.1 : ℂ)) ⁻¹'
    {z | (firstSymbol q a.1 - firstSymbol q (exp lam)).IsRoot z}
  have hf (a) : (bad a).Finite :=
    (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr ((firstSymbol_injective q).ne a.2))).preimage
      (Complex.ofReal_injective.comp Subtype.val_injective).injOn
  -- Baire removes all these finite collision sets at once, even for unsorted rows.
  let _ : LocallyCompactSpace TParameter := isLocallyClosed_Ico.locallyCompactSpace
  apply Dense.mono _ (dense_iInter_of_isOpen (fun a => (hf a).isClosed.isOpen_compl)
    fun a => by simpa only [Set.sdiff_eq, Set.univ_inter] using dense_univ.sdiff_finite (hf a))
  intro t ht a ha
  by_contra h
  apply Set.mem_iInter.mp ht ⟨a, h⟩
  change (firstSymbol q a - firstSymbol q (exp lam)).eval (t.1 : ℂ) = 0
  rw [Polynomial.eval_sub, ha, sub_eq_zero]
  exact (first_diagonal_eval q t lam).symm

private lemma generic_first (q : QParameter) (t : TParameter) (lam : QPartition n)
    (ht : ∀ a : E, (firstSymbol q a).eval (t.1 : ℂ) =
      macdonaldDifferenceEigenvalue n q t 1 lam → a = exp lam)
    {f : P} (hc : f.coeff (exp lam) = 1)
    (he : macdonaldDifferenceNumerator n q t 1 f = macdonaldDifferenceDenominator n *
      (macdonaldDifferenceEigenvalue n q t 1 lam • f)) :
    IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f := by
  obtain ⟨g, hg, _⟩ := existsUnique_macdonaldEigenpolynomial n q t lam
  -- Subtract the normalized joint eigenvector. Its leading coefficient cancels.
  have hg1 : macdonaldDifferenceNumerator n q t 1 g = macdonaldDifferenceDenominator n *
      (macdonaldDifferenceEigenvalue n q t 1 lam • g) := hg.2 0
  have hs : macdonaldDifferenceNumerator n q t 1 (f - g) = macdonaldDifferenceDenominator n *
      (macdonaldDifferenceEigenvalue n q t 1 lam • (f - g)) := by
    rw [smul_sub, mul_sub, ← he, ← hg1]
    simp only [numerator_eq, map_sub, mul_sub, sum_sub_distrib]
  suffices f = g by rwa [this]
  -- Any nonzero remainder would need the very exponent that was cancelled.
  by_contra h
  obtain ⟨a, ha, heq⟩ := maximal_weight_eigenvalue q t _ _ (sub_ne_zero.mpr h) hs
  rw [ht a heq, mem_support_iff, coeff_sub, hc, monic_coeff lam hg.1, sub_self] at ha
  exact ha rfl

private lemma continuous_numerator_eval (q : QParameter) (lam : QPartition n)
    (r : ℕ) (x : V → ℂ) :
    Continuous fun t => eval x (macdonaldDifferenceNumerator n q t r (macdonaldPPoly n q t lam)) := by
  -- Only the cross factors and tableau weights vary with t. The shifts depend on q.
  simp only [numerator_eq, map_sum, map_mul, map_prod]
  apply continuous_finsetSum
  intro I _
  refine Continuous.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetProd _ fun j _ => ?_) ?_
  · simp only [factor, map_sub, apply_ite (eval x), map_mul, eval_C, eval_X]
    split_ifs <;> fun_prop
  · simp only [shift, ← aeval_eq_eval, aeval_bind₁]
    exact continuous_tableau_eval q lam _

/-- For the tableau family of Borodin–Corwin `7.13'`, the first equation of
`prop5` for all positive `t` suffices for monicity and all the normalized
equations, including at zero. This reduction uses `existsUnique_macdonaldEigenpolynomial`. -/
theorem macdonaldPPoly_monic_eigen_iff_first (N : ℕ) (q : QParameter) (lam : QPartition N) :
    (∀ t : TParameter, IsMacdonaldMonic lam (macdonaldPPoly N q t lam) ∧
      IsMacdonaldEigenpolynomial q t lam (macdonaldPPoly N q t lam)) ↔
    ∀ t : TParameter, 0 < t.1 →
      macdonaldDifferenceNumerator N q t 1 (macdonaldPPoly N q t lam) =
      macdonaldDifferenceDenominator N *
        (macdonaldDifferenceEigenvalue N q t 1 lam • macdonaldPPoly N q t lam) := by
  refine ⟨fun h t _ => (h t).2 0, fun h t => ?_⟩
  -- First compare on the dense set where the top weight determines the polynomial.
  have extend (f g : TParameter → ℂ) (hf : Continuous f) (hg : Continuous g)
      (he : ∀ v : TParameter, IsMacdonaldMonic lam (macdonaldPPoly N q v lam) →
        IsMacdonaldEigenpolynomial q v lam (macdonaldPPoly N q v lam) → f v = g v) :
      f t = g t := by
    have hd := (dense_firstSymbol q lam).sdiff_finite (Set.finite_singleton zeroT)
    refine Set.EqOn.closure ?_ hf hg (hd t)
    rintro v ⟨hv, hn⟩
    have hp := lt_of_le_of_ne v.2.1 (fun e => hn (Subtype.ext e.symm : v = zeroT))
    exact (generic_first q v lam hv (macdonaldPPoly_coeff_partition N q v lam) (h v hp)).elim (he v)
  constructor
  · -- Extend symmetry by evaluation. The tableau prefix bounds give triangularity.
    apply (isMacdonaldMonic_macdonaldPPoly_iff N q t lam).mpr
    intro e
    apply MvPolynomial.funext
    intro x
    rw [eval_rename]
    apply extend _ _ (continuous_tableau_eval q lam _) (continuous_tableau_eval q lam _)
    intro v hm _
    rw [← eval_rename, (isMacdonaldMonic_macdonaldPPoly_iff N q v lam).mp hm e]
  · -- The cleared equations are continuous even at t = 0.
    intro r
    apply MvPolynomial.funext
    intro x
    rw [map_mul, ← C_mul', map_mul, eval_C]
    refine extend _ (fun v => eval x (macdonaldDifferenceDenominator N) *
      (macdonaldDifferenceEigenvalue N q v (r.val + 1) lam * eval x (macdonaldPPoly N q v lam)))
      (continuous_numerator_eval q lam _ x) (continuous_const.mul
        (Continuous.mul ?_ (continuous_tableau_eval q lam x))) ?_
    · unfold macdonaldDifferenceEigenvalue
      fun_prop
    · intro v _ hv
      rw [hv r, map_mul, ← C_mul', map_mul, eval_C]

end

end PathLaws.Macdonald
