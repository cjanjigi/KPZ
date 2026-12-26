module

public import PathLaws.Macdonald.Defs.Cauchy
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Order.Interval.Finset.Fin
import all PathLaws.Macdonald.Cauchy
import PathLaws.Macdonald.Givental
import PathLaws.Macdonald.Restriction

/-! The pure Plancherel specialization in Borodin–Corwin `tag1` and `PIeqn`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial
open scoped BigOperators

noncomputable section

private def squarefreeExponent (M d : ℕ) : Fin (M + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if j.val < d then 1 else 0)

private lemma squarefreeExponent_apply (M d : ℕ) (j : Fin (M + 1)) :
    squarefreeExponent M d j = if j.val < d then 1 else 0 := rfl

private lemma squarefreeExponent_le_one (M d : ℕ) (j : Fin (M + 1)) :
    squarefreeExponent M d j ≤ 1 := by
  rw [squarefreeExponent_apply]
  split <;> omega

private def onesPartition (d : ℕ) : Nat.Partition d where
  parts := Multiset.replicate d 1
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.one_pos
  parts_sum := by simp

private lemma eq_onesPartition_of_parts_eq_one {d : ℕ} (nu : Nat.Partition d)
    (h : ∀ r ∈ nu.parts, r = 1) : nu = onesPartition d := by
  have hparts := Multiset.eq_replicate_card.mpr h
  have hcard : nu.parts.card = d := by
    simpa using (congrArg Multiset.sum hparts.symm).trans nu.parts_sum
  exact Nat.Partition.ext (hparts.trans (congrArg (fun k => Multiset.replicate k 1) hcard))

private lemma coeff_psumPart_squarefree_eq_zero {M d : ℕ} (nu : Nat.Partition d)
    (h : nu ≠ onesPartition d) :
    (psumPart (Fin (M + 1)) ℂ nu).coeff (squarefreeExponent M d) = 0 := by
  classical
  -- A part greater than one forces some variable to have exponent greater than one.
  have hpart : ∃ r ∈ nu.parts, 1 < r := by
    by_contra! hn
    exact h (eq_onesPartition_of_parts_eq_one nu fun r hr =>
      (hn r hr).antisymm (nu.parts_pos hr))
  obtain ⟨r, hr, hr1⟩ := hpart
  rw [psumPart, ← Multiset.cons_erase hr, Multiset.map_cons, Multiset.prod_cons, psum, sum_mul,
    coeff_sum]
  apply sum_eq_zero
  intro j _
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
  intro hj
  exfalso
  have hle : r ≤ squarefreeExponent M d j := by
    simpa only [Finsupp.single_eq_same] using (Finsupp.le_def.mp hj j)
  exact (not_lt_of_ge (hle.trans (squarefreeExponent_le_one M d j))) hr1

private lemma coeff_psumPart_ones_squarefree {M d : ℕ} (hd : d ≤ M) :
    (psumPart (Fin (M + 1)) ℂ (onesPartition d)).coeff (squarefreeExponent M d) =
      (d.factorial : ℂ) := by
  classical
  let a := squarefreeExponent M d
  -- The multinomial counts the assignments of the d unit parts to the d chosen variables.
  have hsum : a.sum (fun _ m => m) = d := by
    let j : Fin (M + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
    rw [Finsupp.sum_of_support_subset a (subset_univ a.support) _ (by simp)]
    simp only [a, squarefreeExponent_apply, ← Finset.sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
    have hfilter : (univ.filter fun i : Fin (M + 1) => i.val < d) = Iio j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      rfl
    rw [hfilter, Fin.card_Iio]
    rfl
  have hprod : a.prod (fun _ m => m.factorial) = 1 := by
    apply prod_eq_one
    intro j _
    exact Nat.factorial_eq_one.mpr (squarefreeExponent_le_one M d j)
  change (psumPart (Fin (M + 1)) ℂ (onesPartition d)).coeff a = _
  simp only [psumPart, onesPartition, Multiset.map_replicate, Multiset.prod_replicate, psum,
    pow_one, coeff_sum_X_pow_of_fintype, hsum, ite_true, Finsupp.multinomial, hprod,
    Nat.div_one]
  change ((a.sum (fun _ m => m)).factorial : ℂ) = _
  rw [hsum]

private lemma macdonaldZ_ones_zero (d : ℕ) (q : QParameter) :
    macdonaldZ q zeroT (onesPartition d) = (1 - (q.1 : ℂ)) ^ d * (d.factorial : ℂ) := by
  cases d with
  | zero =>
    simp [macdonaldZ, onesPartition]
  | succ d =>
    have hs : (Multiset.replicate (d + 1) (1 : ℕ)).toFinset = {1} := by
      ext r
      rw [Multiset.mem_toFinset, Multiset.mem_replicate, mem_singleton]
      exact ⟨And.right, fun h => ⟨Nat.succ_ne_zero d, h⟩⟩
    simp only [macdonaldZ, onesPartition, hs, prod_singleton, Multiset.count_replicate_self,
      Nat.cast_one, pow_one, one_mul]
    simp [zeroT]

private lemma coeff_cauchyDegree_squarefree {N M d : ℕ} (hd : d ≤ M)
    (q : QParameter) (z : Fin (N + 1) → ℂ) :
    (macdonaldCauchyDegree (N := M) d q zeroT z).coeff (squarefreeExponent M d) =
      (∑ j, z j) ^ d / (1 - (q.1 : ℂ)) ^ d := by
  classical
  -- The extraction leaves only the partition with d parts equal to one.
  rw [macdonaldCauchyDegree, coeff_sum, sum_eq_single (onesPartition d)]
  · rw [coeff_C_mul, coeff_psumPart_ones_squarefree hd, macdonaldZ_ones_zero]
    simp only [onesPartition, Multiset.map_replicate, Multiset.prod_replicate, pow_one]
    have hf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hf]
  · intro nu _ hnu
    rw [coeff_C_mul, coeff_psumPart_squarefree_eq_zero nu hnu, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- Borodin–Corwin `PIeqn` (1310–1315), specialized to the Plancherel
generating series `tag1` (1245–1250), whose power sums are
`p₁(ρ) = γ(1-q)` and `pᵣ(ρ) = 0` for `r > 1`. The finite-alphabet
identity `macdonald_cauchy_degree_fin` supplies the expansion. Extracting
the squarefree coefficient kills every power-sum product containing a
part greater than one and leaves the `d!` coefficient of `p₁^d`. -/
theorem qWhittaker_plancherel_cauchy_degree (N d : ℕ) (q : QParameter)
    (γ : ℂ) (z : Fin (N + 1) → ℂ) :
    (∑ lam ∈ partitionsOfSize N d,
      qWhittakerP N q lam z * qWhittakerPlancherelCoeff N q γ lam) =
      (γ * (∑ j, z j)) ^ d / (d.factorial : ℂ) := by
  classical
  let M := max N d
  have hNM : N ≤ M := le_max_left _ _
  have hdM : d ≤ M := le_max_right _ _
  let a := squarefreeExponent M d
  let s : ℂ := (γ * (1 - (q.1 : ℂ))) ^ d / (d.factorial : ℂ)
  -- Keep the first alphabet at rank N and extract the squarefree coefficient in stable rank.
  have h := congrArg (fun p : MvPolynomial (Fin (M + 1)) ℂ => p.coeff a)
    (macdonald_cauchy_degree_fin N M d q zeroT z)
  change (∑ lam ∈ (partitionsOfSize M d).filter (fun lam : QPartition M =>
    ∀ i : Fin (M + 1), N < i.val → lam.1 i = 0),
      C (eval z (macdonaldPPoly N q zeroT (padPartition M N lam))) *
        macdonaldQPoly M q zeroT lam).coeff a = _ at h
  rw [coeff_sum, sum_padded_partitions hNM, coeff_cauchyDegree_squarefree hdM] at h
  calc
    _ = s * (∑ lam ∈ partitionsOfSize N d,
        (C (eval z (macdonaldPPoly N q zeroT (padPartition M N (padPartition N M lam)))) *
          macdonaldQPoly M q zeroT (padPartition N M lam)).coeff a) := by
      -- Truncation recovers the original row and padding preserves the dual factor.
      rw [mul_sum]
      apply sum_congr rfl
      intro lam hlam
      have hsize := mem_partitionsOfSize.mp hlam
      have hcoeff : qWhittakerPlancherelCoeff N q γ lam = s * macdonaldB N q zeroT lam *
          (macdonaldPPoly M q zeroT (padPartition N M lam)).coeff a :=
        congrArg (fun e => ((γ * (1 - (q.1 : ℂ))) ^ e / (e.factorial : ℂ)) *
          macdonaldB N q zeroT lam *
            (macdonaldPPoly (max N e) q zeroT (padPartition N (max N e) lam)).coeff
              (squarefreeExponent (max N e) e)) hsize
      simp only [hcoeff, coeff_C_mul, truncate_pad hNM, pad_same, eval_macdonaldPPoly_zero,
        macdonaldQPoly, coeff_smul,
        macdonaldB_padPartition _ _ hNM, smul_eq_mul]
      ac_rfl
    _ = s * ((∑ j, z j) ^ d / (1 - (q.1 : ℂ)) ^ d) := congrArg (s * ·) h
    _ = _ := by
      -- The Plancherel multiplier substitutes γ(1-q) for p₁ and supplies the factorial.
      have hq : (1 - (q.1 : ℂ)) ≠ 0 := by
        exact_mod_cast (sub_pos.mpr q.2.2).ne'
      have hcancel : (1 - (q.1 : ℂ)) ^ d * ((∑ j, z j) ^ d / (1 - (q.1 : ℂ)) ^ d) =
          (∑ j, z j) ^ d := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero d hq)]
      dsimp only [s]
      rw [mul_pow, div_mul_eq_mul_div, mul_assoc, hcancel, ← mul_pow]

private lemma macdonaldB_zero_nonneg (N : ℕ) (q : QParameter) (lam : QPartition N) :
    ∃ b : ℝ, 0 ≤ b ∧ macdonaldB N q zeroT lam = (b : ℂ) := by
  let factor (i : Fin (N + 1)) (c : ℕ) : ℝ :=
    let arm := lam.1 i - (c + 1)
    let leg := (univ.filter (fun j => i < j ∧ c < lam.1 j)).card
    (1 - q.1 ^ arm * 0 ^ (leg + 1)) / (1 - q.1 ^ (arm + 1) * 0 ^ leg)
  refine ⟨∏ i, ∏ c ∈ range (lam.1 i), factor i c, ?_, ?_⟩
  · -- The numerator is one, and q^(arm+1) times 0^leg is strictly less than one.
    refine prod_nonneg fun i _ => prod_nonneg fun c _ => ?_
    let arm := lam.1 i - (c + 1)
    let leg := (univ.filter (fun j => i < j ∧ c < lam.1 j)).card
    change 0 ≤ (1 - q.1 ^ arm * 0 ^ (leg + 1)) / (1 - q.1 ^ (arm + 1) * 0 ^ leg)
    have hq : q.1 ^ (arm + 1) < 1 := pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero arm)
    have hleg : (0 : ℝ) ^ leg ≤ 1 := pow_le_one₀ le_rfl zero_le_one
    have hden : q.1 ^ (arm + 1) * (0 : ℝ) ^ leg < 1 := by
      calc
        _ ≤ q.1 ^ (arm + 1) := mul_le_of_le_one_right (pow_nonneg q.2.1.le _) hleg
        _ < 1 := hq
    rw [zero_pow (Nat.succ_ne_zero leg), mul_zero, sub_zero]
    exact div_nonneg zero_le_one (sub_pos.mpr hden).le
  · simp only [factor, macdonaldB, zeroT, Complex.ofReal_prod, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_zero]

/-- The specialized q-Whittaker case of Borodin–Corwin's nonnegative
specialization proposition (1258), for the Plancherel series `tag1`
(1245–1250). The Lean derivation uses `macdonaldPPoly_coeff_nonneg` from
the tableau formula to show the squarefree polynomial coefficient is
nonnegative, and checks directly that each `t=0` arm–leg factor in
`macdonaldB` is nonnegative. -/
theorem qWhittaker_plancherel_coeff_nonneg (N : ℕ) (q : QParameter)
    (γ : Set.Ici (0 : ℝ)) (lam : QPartition N) :
    ∃ c : ℝ, 0 ≤ c ∧ qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam = (c : ℂ) := by
  let d := partitionSize lam
  let M := max N d
  -- The tableau coefficient at the squarefree monomial is a nonnegative real.
  obtain ⟨a, ha, hap⟩ := macdonaldPPoly_coeff_nonneg M q zeroT
    (padPartition N M lam) (squarefreeExponent M d)
  -- The arm-leg normalization and the scalar in the specialization are nonnegative.
  obtain ⟨b, hb, hbq⟩ := macdonaldB_zero_nonneg N q lam
  let s : ℝ := (γ.1 * (1 - q.1)) ^ d / (d.factorial : ℝ)
  have hs : 0 ≤ s := div_nonneg
    (pow_nonneg (mul_nonneg γ.2 (sub_nonneg.mpr q.2.2.le)) _) (Nat.cast_nonneg _)
  refine ⟨s * b * a, mul_nonneg (mul_nonneg hs hb) ha, ?_⟩
  change ((γ.1 : ℂ) * (1 - (q.1 : ℂ))) ^ d / (d.factorial : ℂ) *
    macdonaldB N q zeroT lam *
      (macdonaldPPoly M q zeroT (padPartition N M lam)).coeff (squarefreeExponent M d) = _
  rw [hbq, hap]
  push_cast [s]
  rfl

end

end PathLaws.Macdonald
