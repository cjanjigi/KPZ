module

public import PathLaws.Macdonald.Eigenbasis
public import PathLaws.Macdonald.PowerSumBasis
import all PathLaws.Macdonald.Eigenbasis
import all PathLaws.Macdonald.DifferenceTriangular
import all PathLaws.Macdonald.MonomialBasis
import PathLaws.Macdonald.PowerSumOrthogonalityAux
import Mathlib.Data.Fin.Tuple.Sort

/-! Replacement derivation of the orthogonality cited in Borodin–Corwin
`MacSymFnSec` (lines 1061–1067). The Cauchy coefficient identity
`eqn12` (lines 1101–1116) and the shift definition (lines 1412–1428)
yield first-operator intertwining. The joint eigenrelation `prop5`
(lines 1429–1437) extends adjointness to the operator family.
Polynomial extension in the parameter includes `t = 0`. -/

@[expose] public section

namespace PathLaws.Macdonald

open Finset KPZErgodicity.GridTail MvPolynomial
open scoped BigOperators

noncomputable section

variable {N d : ℕ}
local notation "V" => Fin (N + 1)
local notation "P" => MvPolynomial V ℂ
local notation "H" => homogeneousSymmetricSubmodule ℂ N d
local notation "p" => MvPolynomial.psumPart V ℂ (n := d)
local notation "D" => differenceLinear (N := N)
local notation "m" => fun lam : QPartition N => MvPolynomial.msymm V ℂ (toNatPartition lam)

private def powerSumCoordinates (B : Module.Basis (Nat.Partition d) ℂ H) :
    P →ₗ[ℂ] (Nat.Partition d → ℂ) :=
  B.equivFun.toLinearMap ∘ₗ (H).subtype.leftInverse

private lemma powerSumCoordinates_basis (B : Module.Basis (Nat.Partition d) ℂ H)
    (hB : ∀ nu, (B nu : P) = p nu) (i j : Nat.Partition d) :
    powerSumCoordinates B (p i) j = if i = j then 1 else 0 := by
  rw [← hB i]
  change B.equivFun ((H).subtype.leftInverse ((H).subtype (B i))) j = _
  rw [LinearMap.leftInverse_apply_of_inj (H).ker_subtype, Module.Basis.equivFun_self]

private lemma sum_powerSumCoordinates (B : Module.Basis (Nat.Partition d) ℂ H)
    (hB : ∀ nu, (B nu : P) = p nu) {f : P} (hf : f ∈ H) :
    ∑ nu, powerSumCoordinates B f nu • p nu = f := by
  have h := congrArg Subtype.val (B.sum_equivFun ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at h
  have hc : powerSumCoordinates B f = B.equivFun ⟨f, hf⟩ := by
    change B.equivFun ((H).subtype.leftInverse ((H).subtype ⟨f, hf⟩)) = _
    rw [LinearMap.leftInverse_apply_of_inj (H).ker_subtype]
  rwa [hc]

private def powerSumFunctional (B : Module.Basis (Nat.Partition d) ℂ H)
    (q : QParameter) (t : TParameter) (f : P) : P →ₗ[ℂ] ℂ :=
  ∑ nu, (powerSumCoordinates B f nu * macdonaldZ q t nu) •
    (LinearMap.proj nu ∘ₗ powerSumCoordinates B)

private lemma powerSumFunctional_apply (B : Module.Basis (Nat.Partition d) ℂ H)
    (q : QParameter) (t : TParameter) (f g : P) :
    powerSumFunctional B q t f g =
      macdonaldPowerSumPair q t (powerSumCoordinates B f) (powerSumCoordinates B g) := by
  simp only [powerSumFunctional, macdonaldPowerSumPair, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

private lemma powerSumFunctional_comm (B : Module.Basis (Nat.Partition d) ℂ H)
    (q : QParameter) (t : TParameter) (f g : P) :
    powerSumFunctional B q t f g = powerSumFunctional B q t g f := by
  simp only [powerSumFunctional_apply, macdonaldPowerSumPair, mul_comm
    (powerSumCoordinates B f _) (powerSumCoordinates B g _)]

private lemma macdonaldZ_ne_zero (q : QParameter) (t : TParameter) (nu : Nat.Partition d) :
    macdonaldZ q t nu ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro r hr
  have hr₀ := nu.parts_pos (Multiset.mem_toFinset.mp hr)
  have hq : (1 : ℂ) - (q.1 : ℂ) ^ r ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ q.2.1.le q.2.2 hr₀.ne')).ne'
  have ht : (1 : ℂ) - (t.1 : ℂ) ^ r ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ t.2.1 t.2.2 hr₀.ne')).ne'
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (mul_ne_zero (by exact_mod_cast hr₀.ne') hq) ht))
    (by exact_mod_cast Nat.factorial_ne_zero _)

private lemma powerSumFunctional_basis (B : Module.Basis (Nat.Partition d) ℂ H)
    (hB : ∀ nu, (B nu : P) = p nu) (q : QParameter) (t : TParameter) (f : P)
    (nu : Nat.Partition d) :
    powerSumFunctional B q t f (p nu) / macdonaldZ q t nu = powerSumCoordinates B f nu := by
  rw [powerSumFunctional_comm, powerSumFunctional_apply, macdonaldPowerSumPair]
  simp only [powerSumCoordinates_basis B hB, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, mul_div_cancel_right₀ _ (macdonaldZ_ne_zero q t nu)]

private lemma difference_adjoint_of_kernel
    (B : Module.Basis (Nat.Partition d) ℂ H) (hB : ∀ nu, (B nu : P) = p nu)
    (q : QParameter) (t : TParameter) (r : ℕ) {f g : P} (hf : f ∈ H) (hg : g ∈ H)
    (hkernel : ∀ L R : P →ₗ[ℂ] ℂ,
      (∑ nu, L (D q t r (p nu)) * R (p nu) / macdonaldZ q t nu) =
        ∑ nu, L (p nu) * R (D q t r (p nu)) / macdonaldZ q t nu) :
    powerSumFunctional B q t f (D q t r g) = powerSumFunctional B q t g (D q t r f) := by
  let L := powerSumFunctional B q t f
  let R := powerSumFunctional B q t g
  -- Pairing against the power sums cancels the diagonal kernel weights.
  have h := hkernel L R
  simp only [mul_div_assoc, mul_comm (L (p _)), L, R, powerSumFunctional_basis B hB] at h
  calc
    _ = L (D q t r (∑ nu, powerSumCoordinates B g nu • p nu)) := by
      rw [sum_powerSumCoordinates B hB hg]
    _ = R (D q t r (∑ nu, powerSumCoordinates B f nu • p nu)) := by
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
    _ = _ := by rw [sum_powerSumCoordinates B hB hf]

private lemma monomial_mem_degree (lam : QPartition N) (h : partitionSize lam = d) :
    m lam ∈ H := by
  subst d
  exact ⟨msymm_isSymmetric _ _ _, OpenMathHelpers.msymm_homogeneous (toNatPartition lam)⟩

private lemma exists_paddedPartition (nu : Nat.Partition d) (h : nu.parts.card ≤ N + 1) :
    ∃ lam : QPartition N, partitionSize lam = d ∧ m lam = msymm V ℂ nu := by
  let a := OpenMathHelpers.repr nu h
  let e : Equiv.Perm V := Tuple.sort (fun i => OrderDual.toDual (a i))
  have hb : Antitone (a ∘ e) := by
    intro i j hij
    exact Tuple.monotone_sort (fun k : V => OrderDual.toDual (a k)) hij
  let lam : QPartition N := ⟨a ∘ e, hb⟩
  have hparts : (toNatPartition lam).parts = nu.parts := by
    rw [← nzParts_exp, ← OpenMathHelpers.nzParts_repr nu h]
    exact nzParts_comp a e
  have hsize : partitionSize lam = d := by
    simpa only [Nat.Partition.parts_sum] using congrArg Multiset.sum hparts
  refine ⟨lam, hsize, ?_⟩
  ext a
  simp only [OpenMathHelpers.coeff_msymm, hparts]

private lemma eigenpolynomials_span (q : QParameter) (t : TParameter) :
    H ≤ Submodule.span ℂ {f : P | ∃ lam : QPartition N, partitionSize lam = d ∧
      IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f} := by
  let E : Set P := {f | ∃ lam : QPartition N, partitionSize lam = d ∧
    IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f}
  let W := Submodule.span ℂ E
  -- Subtract the lower monomials in the monic expansion, in dominance order.
  have hm (lam : QPartition N) (hl : partitionSize lam = d) : m lam ∈ W := by
    induction lam using (measure dominanceRank).wf.induction with
    | h lam ih =>
      obtain ⟨f, ⟨⟨a, ha⟩, he⟩, _⟩ := existsUnique_macdonaldEigenpolynomial N q t lam
      have hf : f ∈ W := Submodule.subset_span ⟨lam, hl, ⟨a, ha⟩, he⟩
      have hsum : (∑ mu ∈ lowerPartitions lam, a mu • m mu) ∈ W :=
        W.sum_mem fun mu hmu => W.smul_mem _ (ih mu (dominanceRank_lt (mem_lowerPartitions.mp hmu))
          ((mem_lowerPartitions.mp hmu).1.trans hl))
      have hz := W.sub_mem hf hsum
      rwa [show f = m lam + ∑ mu ∈ lowerPartitions lam, a mu • m mu from ha,
        add_sub_cancel_right] at hz
  obtain ⟨B, hB⟩ := exists_monomial_basis N d
  intro f hf
  rw [← show ((∑ nu, B.equivFun ⟨f, hf⟩ nu • B nu : H) : P) = f from
      congrArg Subtype.val (B.sum_equivFun ⟨f, hf⟩)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hB]
  exact W.sum_mem fun nu _ => by
    obtain ⟨lam, hl, he⟩ := exists_paddedPartition nu.1 nu.2
    rw [← he]
    exact W.smul_mem _ (hm lam hl)

private lemma monic_mem_degree {f : P} (lam : QPartition N) (hl : partitionSize lam = d)
    (hf : IsMacdonaldMonic lam f) : f ∈ H := by
  obtain ⟨a, ha⟩ := hf
  rw [show f = m lam + ∑ mu ∈ lowerPartitions lam, a mu • m mu from ha]
  exact (H).add_mem (monomial_mem_degree lam hl) ((H).sum_mem fun mu hmu =>
    (H).smul_mem _ (monomial_mem_degree mu ((mem_lowerPartitions.mp hmu).1.trans hl)))

-- The joint eigenrelation `prop5` (lines 1429–1437) extends first-operator
-- adjointness to the full family on the joint eigenbasis.
private lemma powerSumFunctional_adjoint_generic
    (B : Module.Basis (Nat.Partition d) ℂ H) (hB : ∀ nu, (B nu : P) = p nu)
    (q : QParameter) (t : TParameter) (ht : t.1 ≠ 0)
    (hsep : Set.InjOn (macdonaldDifferenceEigenvalue N q t 1) ↑(partitionsOfSize N d))
    (r : ℕ) (hr : 0 < r ∧ r ≤ N + 1) {f g : P} (hf : f ∈ H) (hg : g ∈ H) :
    powerSumFunctional B q t f (D q t r g) = powerSumFunctional B q t g (D q t r f) := by
  let E : Set P := {u | ∃ lam : QPartition N, partitionSize lam = d ∧
    IsMacdonaldMonic lam u ∧ IsMacdonaldEigenpolynomial q t lam u}
  have hfirst {u v : P} (hu : u ∈ H) (hv : v ∈ H) :
      powerSumFunctional B q t u (D q t 1 v) = powerSumFunctional B q t v (D q t 1 u) := by
    apply difference_adjoint_of_kernel B hB q t 1 hu hv
    intro L R
    refine macdonaldCauchyDegree_intertwine_one q t ht _ (fun nu => ?_) L R
    have hn : (p nu).IsSymmetric := by
      rw [← hB nu]
      exact (B nu).property.1
    exact (difference_quotient q t 1 hn).2
  have heigen (u v : P) (hu : u ∈ E) (hv : v ∈ E) :
      powerSumFunctional B q t u (D q t r v) = powerSumFunctional B q t v (D q t r u) := by
    obtain ⟨kap, hkap, hmu, heu⟩ := hu
    obtain ⟨lam, hlam, hmv, hev⟩ := hv
    have he (w : P) (mu : QPartition N) (hw : IsMacdonaldEigenpolynomial q t mu w)
        (i : ℕ) (hi : 0 < i ∧ i ≤ N + 1) :
        D q t i w = macdonaldDifferenceEigenvalue N q t i mu • w := by
      have h := difference_of_quotient q t _ (hw ⟨i - 1, by omega⟩)
      rwa [Nat.sub_add_cancel hi.1] at h
    -- Where the first eigenvalues separate, every joint eigenvector pair diagonalizes the form.
    have h₁ := hfirst (monic_mem_degree kap hkap hmu) (monic_mem_degree lam hlam hmv)
    rw [he u kap heu 1 (by omega), he v lam hev 1 (by omega), map_smul, map_smul,
      powerSumFunctional_comm B q t v u] at h₁
    rw [he u kap heu r hr, he v lam hev r hr, map_smul, map_smul,
      powerSumFunctional_comm B q t v u]
    by_cases heq : kap = lam
    · rw [heq]
    · have hne := (hsep.ne_iff (mem_partitionsOfSize.mpr hlam) (mem_partitionsOfSize.mpr hkap)).mpr (Ne.symm heq)
      have hp : powerSumFunctional B q t u v = 0 := by
        by_contra hp
        exact hne (mul_right_cancel₀ hp h₁)
      simp [hp]
  have hf' : f ∈ Submodule.span ℂ E := eigenpolynomials_span q t hf
  have hg' : g ∈ Submodule.span ℂ E := eigenpolynomials_span q t hg
  -- Extend the eigenvector calculation to the homogeneous symmetric subspace.
  clear hf hg
  induction hf', hg' using Submodule.span_induction₂ with
  | mem_mem u v hu hv => exact heigen u v hu hv
  | zero_left v _ =>
    rw [map_zero, powerSumFunctional_comm B q t 0, map_zero, map_zero]
  | zero_right u _ =>
    rw [map_zero, powerSumFunctional_comm B q t 0, map_zero, map_zero]
  | add_left u v w _ _ _ ihu ihv =>
    rw [map_add, map_add, powerSumFunctional_comm B q t (u + v), map_add,
      powerSumFunctional_comm B q t (D q t r w) u, powerSumFunctional_comm B q t (D q t r w) v,
      ihu, ihv]
  | add_right u v w _ _ _ ihv ihw =>
    rw [map_add, map_add, powerSumFunctional_comm B q t (v + w), map_add,
      powerSumFunctional_comm B q t (D q t r u) v, powerSumFunctional_comm B q t (D q t r u) w,
      ihv, ihw]
  | smul_left a u v _ _ ih =>
    rw [map_smul, map_smul, powerSumFunctional_comm B q t (a • u), map_smul,
      powerSumFunctional_comm B q t (D q t r v) u, ih]
  | smul_right a u v _ _ ih =>
    rw [map_smul, map_smul, powerSumFunctional_comm B q t (a • v), map_smul,
      powerSumFunctional_comm B q t (D q t r u) v, ih]

private lemma powerSumFunctional_represent
    (B : Module.Basis (Nat.Partition d) ℂ H) (hB : ∀ nu, (B nu : P) = p nu)
    (q : QParameter) (t : TParameter) (L : P →ₗ[ℂ] ℂ) (f : P) :
    powerSumFunctional B q t (∑ nu, (L (p nu) / macdonaldZ q t nu) • p nu) f =
      ∑ nu, L (p nu) * powerSumCoordinates B f nu := by
  rw [powerSumFunctional_comm]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun nu _ => by
    calc
      _ = L (p nu) * (powerSumFunctional B q t f (p nu) / macdonaldZ q t nu) := by ring
      _ = _ := by rw [powerSumFunctional_basis B hB]

private lemma kernel_generic (B : Module.Basis (Nat.Partition d) ℂ H)
    (hB : ∀ nu, (B nu : P) = p nu) (q : QParameter) (t : TParameter) (ht : t.1 ≠ 0)
    (hsep : Set.InjOn (macdonaldDifferenceEigenvalue N q t 1) ↑(partitionsOfSize N d))
    (r : ℕ) (hr : 0 < r ∧ r ≤ N + 1) (L R : P →ₗ[ℂ] ℂ) :
    (∑ nu, L (D q t r (p nu)) * R (p nu) / macdonaldZ q t nu) =
      ∑ nu, L (p nu) * R (D q t r (p nu)) / macdonaldZ q t nu := by
  let lift (F : P →ₗ[ℂ] ℂ) : H :=
    ∑ nu, (F (p nu) / macdonaldZ q t nu) • B nu
  have hlift (F : P →ₗ[ℂ] ℂ) :
      (lift F : P) = ∑ nu, (F (p nu) / macdonaldZ q t nu) • p nu := by
    simp only [lift, Submodule.coe_sum, Submodule.coe_smul, hB]
  have h := powerSumFunctional_adjoint_generic B hB q t ht hsep r hr (lift L).property (lift R).property
  have hs (F : P →ₗ[ℂ] ℂ) (u : P) :
      powerSumFunctional B q t (lift F) u = ∑ nu, F (p nu) * powerSumCoordinates B u nu := by
    rw [hlift, powerSumFunctional_represent B hB]
  simp only [hs] at h
  have hc (F : P →ₗ[ℂ] ℂ) (f : P) (hf : f ∈ H) :
      (∑ nu, F (p nu) * powerSumCoordinates B f nu) = F f := by
    calc
      _ = F (∑ nu, powerSumCoordinates B f nu • p nu) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [sum_powerSumCoordinates B hB hf]
  have hmem (u : P) (hu : u ∈ H) : D q t r u ∈ H := by
    have hspan := eigenpolynomials_span (d := d) q t hu
    clear hu
    induction hspan using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨lam, hl, hm, he⟩ := hf
      have he' := difference_of_quotient q t _ (he ⟨r - 1, by omega⟩)
      rw [Nat.sub_add_cancel hr.1] at he'
      rw [he']
      exact (H).smul_mem _ (monic_mem_degree lam hl hm)
    | zero => rw [map_zero]; exact (H).zero_mem
    | add f g hf hg ihf ihg => rw [map_add]; exact (H).add_mem ihf ihg
    | smul c f hf ih => rw [map_smul]; exact (H).smul_mem _ ih
  rw [hc L _ (hmem _ (lift R).property), hc R _ (hmem _ (lift L).property),
    hlift, hlift] at h
  simp only [map_sum, map_smul, smul_eq_mul, div_mul_eq_mul_div] at h
  simpa only [mul_comm (R (p _)), mul_comm (R (D q t r (p _)))] using h

private def inverseZPolynomial (q : QParameter) (nu : Nat.Partition d) : Polynomial ℂ :=
  ∏ r ∈ nu.parts.toFinset,
    (Polynomial.C (((r : ℂ) * (1 - (q.1 : ℂ) ^ r))⁻¹) *
      (1 - Polynomial.X ^ r)) ^ nu.parts.count r *
      Polynomial.C (((nu.parts.count r).factorial : ℂ)⁻¹)

private lemma inverseZPolynomial_eval (q : QParameter) (t : TParameter) (nu : Nat.Partition d) :
    (inverseZPolynomial q nu).eval (t.1 : ℂ) = (macdonaldZ q t nu)⁻¹ := by
  rw [macdonaldZ, ← prod_inv_distrib]
  simp only [inverseZPolynomial, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  apply prod_congr rfl
  intro r _
  have he : ((r : ℂ) * (1 - (q.1 : ℂ) ^ r))⁻¹ * (1 - (t.1 : ℂ) ^ r) =
      (((r : ℂ) * (1 - (q.1 : ℂ) ^ r)) / (1 - (t.1 : ℂ) ^ r))⁻¹ := by
    rw [inv_div, div_eq_mul_inv, mul_comm]
  rw [he, inv_pow, mul_inv_rev]
  exact mul_comm _ _

private lemma difference_functional_polynomial (q : QParameter) (r : ℕ) (f : P)
    (L : P →ₗ[ℂ] ℂ) :
    ∃ A : Polynomial ℂ, ∀ t : TParameter,
      A.eval (t.1 : ℂ) = L (D q t r f) := by
  -- The cleared numerator is polynomial in t, and division uses a fixed linear map.
  let F : Polynomial P := ∑ I ∈ (univ : Finset V).powersetCard r,
    (∏ i, ∏ j ∈ univ.erase i, if i ∈ I ∧ j ∉ I
      then Polynomial.X * Polynomial.C (X i) - Polynomial.C (X j)
      else Polynomial.C (X i - X j)) * Polynomial.C (DifferenceTriangular.shift (q.1 : ℂ) I f)
  let M := L ∘ₗ (denominatorMul N).leftInverse
  refine ⟨∑ n ∈ F.support, Polynomial.monomial n (M (F.coeff n)), fun t => ?_⟩
  have hF : F.eval (C (t.1 : ℂ)) = macdonaldDifferenceNumerator N q t r f := by
    rw [DifferenceTriangular.numerator_eq]
    simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_C]
    apply sum_congr rfl
    intro I _
    congr 1
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases h : i ∈ I ∧ j ∉ I <;>
      simp [h, DifferenceTriangular.factor, mul_comm (X i) (C (t.1 : ℂ))]
  have hEval : F.eval (C (t.1 : ℂ)) =
      ∑ n ∈ F.support, F.coeff n * C (t.1 : ℂ) ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
  change _ = M (numeratorLinear q t r f)
  rw [numeratorLinear_apply, ← hF, hEval, map_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply sum_congr rfl
  intro n _
  rw [← map_pow, mul_comm (F.coeff n) (C _), ← smul_eq_C_mul, map_smul, smul_eq_mul]
  exact mul_comm _ _

private lemma difference_kernel (B : Module.Basis (Nat.Partition d) ℂ H)
    (hB : ∀ nu, (B nu : P) = p nu) (q : QParameter) (t : TParameter)
    (r : ℕ) (hr : 0 < r ∧ r ≤ N + 1) (L R : P →ₗ[ℂ] ℂ) :
    (∑ nu, L (D q t r (p nu)) * R (p nu) / macdonaldZ q t nu) =
      ∑ nu, L (p nu) * R (D q t r (p nu)) / macdonaldZ q t nu := by
  classical
  let e (mu : QPartition N) := diagonalPolynomial fun i => (q.1 : ℂ) ^ mu.1 i
  have he : Function.Injective e := by
    intro mu nu h
    apply Subtype.ext
    funext i
    apply (pow_right_strictAnti₀ q.2.1 q.2.2).injective
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using congrFun (diagonalPolynomial_injective h) i
  obtain ⟨A, hA, hsep⟩ := polynomial_separator (partitionsOfSize N d) e he
  choose PL hPL using fun nu : Nat.Partition d => difference_functional_polynomial q r (p nu) L
  choose PR hPR using fun nu : Nat.Partition d => difference_functional_polynomial q r (p nu) R
  let F : Polynomial ℂ := (∑ nu, PL nu * Polynomial.C (R (p nu)) * inverseZPolynomial q nu) -
    ∑ nu, Polynomial.C (L (p nu)) * PR nu * inverseZPolynomial q nu
  have heval (v : TParameter) :
      F.eval (v.1 : ℂ) =
        (∑ nu, L (D q v r (p nu)) * R (p nu) / macdonaldZ q v nu) -
        ∑ nu, L (p nu) * R (D q v r (p nu)) / macdonaldZ q v nu := by
    simp only [F, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, hPL, hPR, inverseZPolynomial_eval, div_eq_mul_inv]
  -- Clear the exceptional parameters by multiplying by their nonzero polynomial.
  have hzero : Polynomial.X * A * F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let _ : Infinite TParameter := Set.Ico.infinite zero_lt_one
    have hinj : Function.Injective (fun v : TParameter => (v.1 : ℂ)) :=
      Complex.ofReal_injective.comp Subtype.val_injective
    apply ((Set.infinite_univ : (Set.univ : Set TParameter).Infinite).image hinj.injOn).mono
    rintro _ ⟨v, _, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, heval]
    by_cases hv : v.1 = 0
    · simp [hv]
    by_cases hAv : A.eval (v.1 : ℂ) = 0
    · simp [hAv]
    have hs : Set.InjOn (macdonaldDifferenceEigenvalue N q v 1) ↑(partitionsOfSize N d) := by
      simpa only [e, first_diagonal_eval] using hsep _ hAv
    rw [kernel_generic B hB q v hv hs r hr L R, sub_self, mul_zero]
  have hF := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero Polynomial.X_ne_zero hA)
  exact sub_eq_zero.mp (by rw [← heval, hF, Polynomial.eval_zero])

/-- Distinct monic Macdonald eigenpolynomials are orthogonal for the
power-sum scalar product of Borodin–Corwin `MacSymFnSec` in stable rank.
This proves the orthogonality cited at lines 1061–1067, using the Cauchy
coefficient identity at lines 1101–1116 and `prop5` at lines 1412–1437.
The alphabet intertwining and adjointness are derived in Lean, then extended
polynomially through `t = 0`. -/
theorem macdonaldPowerSumPair_eq_zero_of_ne (N d : ℕ) (hd : d ≤ N + 1)
    (q : QParameter) (t : TParameter) (kap lam : QPartition N)
    (hkap : partitionSize kap = d) (hlam : partitionSize lam = d) (hne : kap ≠ lam)
    (a b : Nat.Partition d → ℂ)
    (ha : IsMacdonaldMonic kap (∑ nu, a nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu))
    (hb : IsMacdonaldMonic lam (∑ nu, b nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu))
    (hEa : IsMacdonaldEigenpolynomial q t kap
      (∑ nu, a nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu))
    (hEb : IsMacdonaldEigenpolynomial q t lam
      (∑ nu, b nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu)) :
    macdonaldPowerSumPair q t a b = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_powerSum_basis N d hd
  let f : MvPolynomial (Fin (N + 1)) ℂ := ∑ nu, a nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu
  let g : MvPolynomial (Fin (N + 1)) ℂ := ∑ nu, b nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu
  have hf : f ∈ homogeneousSymmetricSubmodule ℂ N d := monic_mem_degree kap hkap ha
  have hg : g ∈ homogeneousSymmetricSubmodule ℂ N d := monic_mem_degree lam hlam hb
  -- The joint eigenrelation identifies at least one operator with distinct eigenvalues.
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1),
      macdonaldDifferenceEigenvalue N q t (i.val + 1) lam ≠
        macdonaldDifferenceEigenvalue N q t (i.val + 1) kap := by
    by_contra! he
    exact hne ((macdonaldDifference_eigenvalues_injective N q t (funext he)).symm)
  have h := difference_adjoint_of_kernel B hB q t (i.val + 1) hf hg
    (difference_kernel B hB q t _ ⟨by omega, i.isLt⟩)
  -- Move the operator across the pairing and cancel the difference of its eigenvalues.
  rw [difference_of_quotient q t _ (hEa i), difference_of_quotient q t _ (hEb i),
    map_smul, map_smul, powerSumFunctional_comm B q t g f] at h
  have hz : powerSumFunctional B q t f g = 0 := by
    by_contra hz
    exact hi (mul_right_cancel₀ hz h)
  have hcoords (c : Nat.Partition d → ℂ) :
      powerSumCoordinates B (∑ nu, c nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu) = c := by
    funext j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      powerSumCoordinates_basis B hB, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rwa [powerSumFunctional_apply, hcoords, hcoords] at hz

end

end PathLaws.Macdonald
