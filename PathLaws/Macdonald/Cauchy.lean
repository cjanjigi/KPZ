module

public import PathLaws.Macdonald.Defs.Cauchy
import PathLaws.Macdonald.DualFactor
import all PathLaws.Macdonald.DualFactorAux
import all PathLaws.Macdonald.PowerSumOrthogonality
import all PathLaws.Macdonald.Restriction

/-! The degreewise Cauchy identity in Borodin–Corwin `PiSec`. The argument
reconstructs `PiDef1` (BC, lines 1103–1106) by dual-basis evaluation and uses
the zero specialization leading to `PIeqn` (BC, lines 1310–1315). For the
product identity `eqn12`, BC cite Macdonald, *Symmetric Functions and Hall
Polynomials*, VI (2.5), at line 1108; BC display the following exponential at
line 1114. `coeff_macdonaldCauchyProduct` in `CauchyProduct.lean` is the
separate Lean derivation comparing the formal coefficients of that product
with the following exponential. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

private lemma eval_psumPart {N d : ℕ} (x : Fin (N + 1) → ℂ) (nu : Nat.Partition d) :
    eval x (psumPart (Fin (N + 1)) ℂ nu) =
      (nu.parts.map (fun r => ∑ i, x i ^ r)).prod := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def,
    psum, map_sum, map_pow, eval_X]

private lemma dual_pair {N d : ℕ} (hd : d ≤ N + 1) (q : QParameter) (t : TParameter)
    (kap lam : QPartition N) (hk : partitionSize kap = d) (hl : partitionSize lam = d)
    (a c : Nat.Partition d → ℂ)
    (ha : sumPowers N a = macdonaldPPoly N q t kap)
    (hc : sumPowers N c = macdonaldPPoly N q t lam) :
    macdonaldB N q t kap * macdonaldPowerSumPair q t a c = if kap = lam then 1 else 0 := by
  by_cases he : kap = lam
  · subst lam
    -- Uniqueness of coordinates transfers the reciprocal norm to this expansion.
    obtain ⟨w, hw, hnorm⟩ := macdonaldB_mul_powerSumPair_self N d hd q t kap hk
    rw [sumPowers_injective hd (ha.trans hw.symm), sumPowers_injective hd (hc.trans hw.symm),
      ite_eq_left rfl]
    exact hnorm
  · have hk' := macdonaldPPoly_monic_eigen N q t kap
    have hl' := macdonaldPPoly_monic_eigen N q t lam
    -- Transport the eigenbasis orthogonality through the two coordinate expansions.
    unfold sumPowers at ha hc
    have hzero := macdonaldPowerSumPair_eq_zero_of_ne N d hd q t kap lam hk hl he a c
      (ha ▸ hk'.1) (hc ▸ hl'.1) (ha ▸ hk'.2) (hc ▸ hl'.2)
    rw [ite_eq_right he, hzero, mul_zero]

private lemma cauchy_stable (N d : ℕ) (hd : d ≤ N + 1) (q : QParameter) (t : TParameter)
    (x : Fin (N + 1) → ℂ) :
    (∑ lam ∈ partitionsOfSize N d,
      C (eval x (macdonaldPPoly N q t lam)) * macdonaldQPoly N q t lam) =
      macdonaldCauchyDegree d q t x := by
  obtain ⟨B, hB⟩ := exists_powerSum_basis N d hd
  let P := macdonaldPPoly N q t
  let b := macdonaldB N q t
  let E : MvPolynomial (Fin (N + 1)) ℂ →ₗ[ℂ] ℂ := (aeval x).toLinearMap
  let p := psumPart (Fin (N + 1)) ℂ (n := d)
  let A := powerSumCoordinates B
  let pair := powerSumFunctional B q t
  let s := partitionsOfSize N d
  -- Choose the coordinates in the stable power-sum basis.
  have hchar (lam : QPartition N) := macdonaldPPoly_monic_eigen N q t lam
  have hP (lam : QPartition N) (hlam : lam ∈ s) :
      (∑ nu, A (P lam) nu • p nu) = P lam :=
    sum_powerSumCoordinates B hB (monic_mem_degree lam (mem_partitionsOfSize.mp hlam) (hchar lam).1)
  -- The reciprocal norm and orthogonality make Q dual to P.
  have hdual (kap lam : QPartition N) (hkap : kap ∈ s) (hlam : lam ∈ s) :
      b kap * pair (P kap) (P lam) = if kap = lam then 1 else 0 := by
    rw [powerSumFunctional_apply]
    exact dual_pair hd q t kap lam (mem_partitionsOfSize.mp hkap) (mem_partitionsOfSize.mp hlam)
      (A (P kap)) (A (P lam)) (hP kap hkap) (hP lam hlam)
  -- The sum of the dual pairings with coefficients P(x) reproduces evaluation.
  let L := ∑ lam ∈ s, (E (P lam) * b lam) • pair (P lam)
  have hL (lam : QPartition N) (hlam : lam ∈ s) : L (P lam) = E (P lam) := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    calc
      _ = ∑ kap ∈ s, if kap = lam then E (P kap) else 0 := by
        apply sum_congr rfl
        intro kap hkap
        rw [hdual kap lam hkap hlam, mul_ite, mul_one, mul_zero]
      _ = _ := by rw [sum_ite_eq', ite_eq_left hlam]
  have hspan : homogeneousSymmetricSubmodule ℂ N d ≤ LinearMap.ker (L - E) := by
    refine (eigenpolynomials_span q t).trans (Submodule.span_le.mpr ?_)
    rintro f ⟨lam, hsize, hf, he⟩
    have hEq : f = P lam :=
      (existsUnique_macdonaldEigenpolynomial N q t lam).unique ⟨hf, he⟩ (hchar lam)
    change f ∈ LinearMap.ker (L - E)
    rw [hEq, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hL lam (mem_partitionsOfSize.mpr hsize)
  -- Test evaluation on each power sum and divide by its diagonal norm.
  have hcoeff (nu : Nat.Partition d) :
      (∑ lam ∈ s, (E (P lam) * b lam) * A (P lam) nu) =
        E (p nu) / macdonaldZ q t nu := by
    have hp : p nu ∈ homogeneousSymmetricSubmodule ℂ N d := by
      change psumPart (Fin (N + 1)) ℂ nu ∈ _
      rw [← hB nu]
      exact (B nu).property
    have hel : L (p nu) = E (p nu) :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (hspan hp))
    rw [← hel]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_div, mul_div_assoc]
    apply sum_congr rfl
    intro lam _
    exact congrArg ((E (P lam) * b lam) * ·) (powerSumFunctional_basis B hB q t (P lam) nu).symm
  -- Reassemble the power-sum coordinates as a polynomial in the second alphabet.
  calc
    _ = ∑ lam ∈ s, (E (P lam) * b lam) • P lam := by
      simp only [s, E, P, b, macdonaldQPoly, C_mul', smul_smul,
        AlgHom.toLinearMap_apply, aeval_eq_eval]
    _ = ∑ nu, (∑ lam ∈ s, (E (P lam) * b lam) * A (P lam) nu) • p nu := by
      rw [show (∑ nu, (∑ lam ∈ s, (E (P lam) * b lam) * A (P lam) nu) • p nu) =
          ∑ lam ∈ s, ∑ nu, ((E (P lam) * b lam) * A (P lam) nu) • p nu by
        simp only [sum_smul]
        exact sum_comm]
      apply sum_congr rfl
      intro lam hlam
      calc
        _ = (E (P lam) * b lam) • (∑ nu, A (P lam) nu • p nu) :=
          congrArg ((E (P lam) * b lam) • ·) (hP lam hlam).symm
        _ = _ := by simp only [smul_sum, smul_smul]
    _ = macdonaldCauchyDegree d q t x := by
      unfold macdonaldCauchyDegree
      apply sum_congr rfl
      intro nu _
      rw [hcoeff, C_mul']
      change (eval x (psumPart (Fin (N + 1)) ℂ nu) / macdonaldZ q t nu) • p nu = _
      rw [eval_psumPart]

private lemma partitionSize_pad {K N : ℕ} (hNK : N ≤ K) (lam : QPartition N) :
    partitionSize (padPartition N K lam) = partitionSize lam := by
  let e : Fin (N + 1) ↪ Fin (K + 1) :=
    ⟨Fin.castLE (Nat.succ_le_succ hNK), Fin.castLE_injective _⟩
  let f := (padPartition N K lam).1
  change ∑ i, f i = ∑ i, lam.1 i
  calc
    _ = ∑ j ∈ (univ.map e), f j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hn : ¬ j.val ≤ N := by
        intro h
        exact hj (mem_map.mpr ⟨⟨j.val, Nat.lt_succ_of_le h⟩, mem_univ _, Fin.ext rfl⟩)
      exact OpenMathHelpers.padPartition_apply_eq_zero N K lam j hn
    _ = _ := by
      rw [sum_map]
      exact sum_congr rfl fun i _ => OpenMathHelpers.padPartition_apply_castLE N K hNK lam i

private lemma truncate_pad {K N M : ℕ} (hNK : N ≤ K) (lam : QPartition N) :
    padPartition K M (padPartition N K lam) = padPartition N M lam := by
  apply Subtype.ext
  funext i
  by_cases hi : i.val < K + 1
  · simp only [padPartition, dite_eq_left hi]
  · have hn : ¬ i.val < N + 1 := by omega
    simp only [padPartition, dite_eq_right hi, dite_eq_right hn]

private lemma pad_truncate {K N : ℕ} (lam : QPartition K)
    (h : ∀ i : Fin (K + 1), N < i.val → lam.1 i = 0) :
    padPartition N K (padPartition K N lam) = lam := by
  apply Subtype.ext
  funext i
  by_cases hi : i.val < N + 1
  · simp only [padPartition, dite_eq_left hi, dite_eq_left i.isLt]
  · simp only [padPartition, dite_eq_right hi, h i (by omega)]

private lemma pad_same {N : ℕ} (lam : QPartition N) : padPartition N N lam = lam := by
  apply Subtype.ext
  funext i
  simp only [padPartition, dite_eq_left i.isLt]

private lemma sum_padded_partitions {K N d : ℕ} (hNK : N ≤ K) {R : Type*} [AddCommMonoid R]
    (f : QPartition K → R) :
    (∑ lam ∈ (partitionsOfSize K d).filter (fun lam =>
      ∀ i : Fin (K + 1), N < i.val → lam.1 i = 0), f lam) =
      ∑ lam ∈ partitionsOfSize N d, f (padPartition N K lam) := by
  -- Match the surviving stable partitions with their truncated rows.
  refine sum_bij' (fun lam _ => padPartition K N lam) (fun lam _ => padPartition N K lam)
    ?_ ?_ ?_ ?_ ?_
  · intro lam hlam
    obtain ⟨hs, hz⟩ := mem_filter.mp hlam
    apply mem_partitionsOfSize.mpr
    rw [← partitionSize_pad hNK (padPartition K N lam), pad_truncate lam hz]
    exact mem_partitionsOfSize.mp hs
  · intro lam hlam
    refine mem_filter.mpr ⟨mem_partitionsOfSize.mpr ?_, ?_⟩
    · rw [partitionSize_pad hNK]
      exact mem_partitionsOfSize.mp hlam
    · intro i hi
      exact OpenMathHelpers.padPartition_apply_eq_zero N K lam i (Nat.not_le.mpr hi)
  · intro lam hlam
    exact pad_truncate lam (mem_filter.mp hlam).2
  · intro lam _
    rw [truncate_pad hNK lam, pad_same]
  · intro lam hlam
    rw [pad_truncate lam (mem_filter.mp hlam).2]

private lemma restrict_psumPart {K N d : ℕ} (hNK : N ≤ K) (nu : Nat.Partition d) :
    restrictVariables ℂ K N (psumPart (Fin (K + 1)) ℂ nu) =
      psumPart (Fin (N + 1)) ℂ nu := by
  let a : Nat.Partition d → ℂ := fun mu => if mu = nu then 1 else 0
  have hsingle (R : ℕ) : sumPowers R a = psumPart (Fin (R + 1)) ℂ nu := by
    simp only [sumPowers, a, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  exact (congrArg (restrictVariables ℂ K N) (hsingle K).symm).trans
    ((restrict_sumPowers K N hNK a).trans (hsingle N))

private lemma restrict_Q {K N : ℕ} (hNK : N ≤ K) (q : QParameter) (t : TParameter)
    (lam : QPartition K) :
    restrictVariables ℂ K N (macdonaldQPoly K q t lam) =
      if ∀ i : Fin (K + 1), N < i.val → lam.1 i = 0 then
        macdonaldQPoly N q t (padPartition K N lam)
      else 0 := by
  -- Restriction of P kills the long rows and padding preserves the arm and leg factors.
  rw [macdonaldQPoly, map_smul, restrictVariables_macdonaldPPoly K N hNK]
  split_ifs with h
  · rw [macdonaldQPoly, ← macdonaldB_padPartition K N hNK q t (padPartition K N lam),
      pad_truncate lam h]
  · exact smul_zero _

private lemma eval_padded_P {K M N : ℕ} (hMK : M ≤ K) (hNK : N ≤ K)
    (q : QParameter) (t : TParameter) (x : Fin (M + 1) → ℂ) (lam : QPartition N) :
    eval (extendByZero K x) (macdonaldPPoly K q t (padPartition N K lam)) =
      if ∀ i : Fin (N + 1), M < i.val → lam.1 i = 0 then
        eval x (macdonaldPPoly M q t (padPartition N M lam))
      else 0 := by
  have htail : (∀ i : Fin (K + 1), M < i.val → (padPartition N K lam).1 i = 0) ↔
      ∀ i : Fin (N + 1), M < i.val → lam.1 i = 0 := by
    constructor
    · intro h i hi
      rw [← OpenMathHelpers.padPartition_apply_castLE N K hNK lam i]
      exact h (i.castLE (Nat.succ_le_succ hNK)) hi
    · intro h i hi
      by_cases hin : i.val ≤ N
      · rw [OpenMathHelpers.padPartition_apply_of_le N K lam i hin]
        exact h ⟨i.val, Nat.lt_succ_of_le hin⟩ hi
      · exact OpenMathHelpers.padPartition_apply_eq_zero N K lam i hin
  rw [eval_macdonaldPPoly_extendByZero M K hMK, truncate_pad hNK]
  simp only [htail]

open MvPolynomial in
/-- Borodin–Corwin `PIeqn` in degree `d` for any two finite alphabets.
The second alphabet restriction selects partitions fitting that alphabet;
the explicit filter selects those fitting the first. This is the zero
specialization of the degreewise dual-basis identity described in the module
documentation. -/
theorem macdonald_cauchy_degree_fin (M N d : ℕ) (q : QParameter) (t : TParameter)
    (x : Fin (M + 1) → ℂ) :
    (∑ lam ∈ (partitionsOfSize N d).filter (fun lam =>
        ∀ i : Fin (N + 1), M < i.val → lam.1 i = 0),
      C (eval x (macdonaldPPoly M q t (padPartition N M lam))) *
        macdonaldQPoly N q t lam) =
      macdonaldCauchyDegree d q t x := by
  let K := max (max M N) d
  have hMK : M ≤ K := (le_max_left M N).trans (le_max_left _ _)
  have hNK : N ≤ K := (le_max_right M N).trans (le_max_left _ _)
  have hd : d ≤ K + 1 := (le_max_right (max M N) d).trans (Nat.le_succ K)
  let z := extendByZero K x
  let R := restrictVariables ℂ K N
  -- Start in a common stable rank and specialize the second alphabet by restriction.
  have h := congrArg R (cauchy_stable K d hd q t z)
  -- Each power sum restricts to the corresponding power sum in the smaller alphabet.
  have hright : R (macdonaldCauchyDegree (N := K) d q t z) =
      macdonaldCauchyDegree (N := N) d q t x := by
    unfold macdonaldCauchyDegree
    rw [map_sum]
    apply sum_congr rfl
    intro nu _
    have hp : eval z (psumPart (Fin (K + 1)) ℂ nu) =
        eval x (psumPart (Fin (M + 1)) ℂ nu) := by
      rw [← eval_restrictVariables K x, restrict_psumPart hMK]
    rw [map_mul, algHom_C, algebraMap_eq, restrict_psumPart hNK,
      ← eval_psumPart, ← eval_psumPart, hp]
  rw [hright] at h
  refine Eq.trans ?_ h
  -- Discard the partitions that fail the second rank, then those that fail the first.
  simp only [R, map_sum, map_mul, algHom_C, algebraMap_eq, restrict_Q hNK, mul_ite, mul_zero,
    ← sum_filter]
  rw [sum_padded_partitions hNK]
  rw [sum_filter]
  apply sum_congr rfl
  intro lam _
  simp only [truncate_pad hNK, pad_same, z, eval_padded_P hMK hNK q t x lam]
  split_ifs with htail
  · rfl
  · rw [map_zero, zero_mul]

/-- Borodin–Corwin `PIeqn` in degree `d` and equal finite ranks, in the
power-sum form used by the Plancherel coefficient extraction. -/
theorem macdonald_cauchy_degree (N d : ℕ) (q : QParameter) (t : TParameter)
    (x : Fin (N + 1) → ℂ) :
    (∑ lam ∈ partitionsOfSize N d,
      MvPolynomial.C
        (macdonaldB N q t lam * MvPolynomial.eval x (macdonaldPPoly N q t lam)) *
        macdonaldPPoly N q t lam) =
    ∑ nu : Nat.Partition d,
      MvPolynomial.C
        ((nu.parts.map (fun r => ∑ i, x i ^ r)).prod / macdonaldZ q t nu) *
        MvPolynomial.psumPart (Fin (N + 1)) ℂ nu := by
  -- In equal ranks the length filter is vacuous and Q contributes the scalar b.
  have hfilter : (partitionsOfSize N d).filter (fun lam =>
      ∀ i : Fin (N + 1), N < i.val → lam.1 i = 0) = partitionsOfSize N d := by
    apply filter_true_of_mem
    intro _ _ i hi
    omega
  simpa only [hfilter, pad_same, macdonaldQPoly, C_mul',
    smul_smul, mul_comm (eval x _), macdonaldCauchyDegree] using
      macdonald_cauchy_degree_fin N N d q t x

end

end PathLaws.Macdonald
