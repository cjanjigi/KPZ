module

public import PathLaws.Macdonald.DualFactorPieri
public import PathLaws.Macdonald.PowerSumOrthogonality
public import PathLaws.Macdonald.Branching
import all PathLaws.Macdonald.DualFactorPieri
import all PathLaws.Macdonald.BranchingAux

/-! Multiplication by the first power sum and its adjoint in power-sum coordinates. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {N d : ℕ}

private def sumPowers (N : ℕ) {d : ℕ} (a : Nat.Partition d → ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ nu, a nu • psumPart (Fin (N + 1)) ℂ nu

private lemma sumPowers_injective (hd : d ≤ N + 1) :
    Function.Injective (sumPowers N (d := d)) := by
  obtain ⟨B, hB⟩ := exists_powerSum_basis N d hd
  intro a b h
  have he : (∑ nu, a nu • B nu) = ∑ nu, b nu • B nu := by
    apply Subtype.ext
    simpa only [sumPowers, Submodule.coe_sum, Submodule.coe_smul, hB] using h
  funext nu
  have hc := congrArg (fun f => B.equivFun f nu) he
  simpa only [map_sum, map_smul, Module.Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using hc

private lemma coords_exists (hd : d ≤ N + 1) (q : QParameter) (t : TParameter)
    (lam : QPartition N) (hlam : partitionSize lam = d) :
    ∃ a : Nat.Partition d → ℂ, sumPowers N a = macdonaldPPoly N q t lam := by
  obtain ⟨B, hB⟩ := exists_powerSum_basis N d hd
  have hm : macdonaldPPoly N q t lam ∈ homogeneousSymmetricSubmodule ℂ N d := by
    constructor
    · exact (isMacdonaldMonic_macdonaldPPoly_iff N q t lam).mp
        (macdonaldPPoly_monic_eigen N q t lam).1
    · rw [← hlam]
      exact macdonaldPPoly_isHomogeneous N q t lam
  use B.equivFun ⟨macdonaldPPoly N q t lam, hm⟩
  simpa only [sumPowers, ← hB, ← Submodule.coe_smul, ← Submodule.coe_sum] using
    congrArg Subtype.val (B.sum_equivFun ⟨macdonaldPPoly N q t lam, hm⟩)

private def insertOne (nu : Nat.Partition d) : Nat.Partition (d + 1) where
  parts := 1 ::ₘ nu.parts
  parts_pos := by
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · decide
    · exact nu.parts_pos hp
  parts_sum := by rw [Multiset.sum_cons, nu.parts_sum, add_comm]

private def eraseOne (nu : Nat.Partition (d + 1)) (h : 1 ∈ nu.parts) : Nat.Partition d where
  parts := nu.parts.erase 1
  parts_pos := fun hp => nu.parts_pos (Multiset.mem_of_mem_erase hp)
  parts_sum := by
    have he := congrArg Multiset.sum (Multiset.cons_erase h)
    rw [Multiset.sum_cons, nu.parts_sum] at he
    omega

private def withOne (d : ℕ) : Nat.Partition d ≃ {nu : Nat.Partition (d + 1) // 1 ∈ nu.parts} where
  toFun nu := ⟨insertOne nu, Multiset.mem_cons_self _ _⟩
  invFun nu := eraseOne nu.val nu.property
  left_inv nu := Nat.Partition.ext (Multiset.erase_cons_head 1 nu.parts)
  right_inv nu := Subtype.ext (Nat.Partition.ext (Multiset.cons_erase nu.property))

private def multiplyP1 (a : Nat.Partition d → ℂ) (nu : Nat.Partition (d + 1)) : ℂ :=
  if h : 1 ∈ nu.parts then a (eraseOne nu h) else 0

private def extractP1 (b : Nat.Partition (d + 1) → ℂ) (nu : Nat.Partition d) : ℂ :=
  ((nu.parts.count 1 + 1 : ℕ) : ℂ) * b (insertOne nu)

private lemma sum_insertOne {A : Type*} [AddCommMonoid A] (f : Nat.Partition (d + 1) → A)
    (hf : ∀ nu, 1 ∉ nu.parts → f nu = 0) :
    (∑ nu, f nu) = ∑ nu : Nat.Partition d, f (insertOne nu) := by
  rw [← sum_filter_of_ne (s := univ) (p := fun nu => 1 ∈ (nu : Nat.Partition (d + 1)).parts)
    (fun nu _ hn => by by_contra h; exact hn (hf nu h))]
  symm
  refine sum_nbij (fun nu => insertOne nu) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro nu _
    simp [insertOne]
  · intro a b _ _ h
    exact (withOne d).injective (Subtype.ext h)
  · intro nu h
    let v : {nu : Nat.Partition (d + 1) // 1 ∈ nu.parts} := ⟨nu, (mem_filter.mp h).2⟩
    exact ⟨(withOne d).symm v, mem_univ _, congrArg Subtype.val ((withOne d).apply_symm_apply v)⟩

private lemma sumPowers_multiplyP1 (a : Nat.Partition d → ℂ) :
    sumPowers N (multiplyP1 a) = psum (Fin (N + 1)) ℂ 1 * sumPowers N a := by
  -- Inserting a part of size one adds the factor p₁ to the basis element.
  unfold sumPowers
  rw [sum_insertOne _ (fun nu hn => by simp [multiplyP1, hn]), mul_sum]
  apply sum_congr rfl
  intro nu _
  have hn : 1 ∈ (insertOne nu).parts := ((withOne d) nu).property
  rw [multiplyP1, dite_eq_left hn]
  change a ((withOne d).symm ((withOne d) nu)) • _ = _
  rw [(withOne d).symm_apply_apply]
  simp only [insertOne, psumPart, Multiset.map_cons, Multiset.prod_cons, Algebra.mul_smul_comm]

private lemma Z_insertOne (q : QParameter) (t : TParameter) (nu : Nat.Partition d) :
    macdonaldZ q t (insertOne nu) =
      ((1 - (q.val : ℂ)) / (1 - (t.val : ℂ))) *
        ((nu.parts.count 1 + 1 : ℕ) : ℂ) * macdonaldZ q t nu := by
  -- The only changed multiplicity is that of the first power sum.
  let f (r : ℕ) := (r : ℂ) * (1 - (q.val : ℂ) ^ r) / (1 - (t.val : ℂ) ^ r)
  let g (r : ℕ) (m : ℕ) := f r ^ m * (m.factorial : ℂ)
  let s := nu.parts.toFinset.erase 1
  have hs : 1 ∉ s := notMem_erase _ _
  have hp : (insertOne nu).parts.toFinset = insert 1 s := by
    simp [insertOne, s]
  rw [macdonaldZ, hp, prod_insert hs, macdonaldZ]
  change g 1 ((1 ::ₘ nu.parts).count 1) * (∏ r ∈ s, g r ((1 ::ₘ nu.parts).count r)) =
    _ * _ * ∏ r ∈ nu.parts.toFinset, g r (nu.parts.count r)
  have he : (∏ r ∈ s, g r ((1 ::ₘ nu.parts).count r)) =
      ∏ r ∈ s, g r (nu.parts.count r) := by
    apply prod_congr rfl
    intro r hr
    simp [(mem_erase.mp hr).1]
  have ht' : (∏ r ∈ nu.parts.toFinset, g r (nu.parts.count r)) =
      g 1 (nu.parts.count 1) * ∏ r ∈ s, g r (nu.parts.count r) := by
    by_cases h : 1 ∈ nu.parts.toFinset
    · exact (mul_prod_erase _ _ h).symm
    · have hz : nu.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h)
      simp [s, erase_eq_of_notMem h, g, hz]
  rw [he, ht']
  simp only [Multiset.count_cons_self, g, f, Nat.cast_one, one_mul,
    pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

private lemma pair_multiplyP1 (q : QParameter) (t : TParameter)
    (a : Nat.Partition d → ℂ) (b : Nat.Partition (d + 1) → ℂ) :
    macdonaldPowerSumPair q t (multiplyP1 a) b =
      ((1 - (q.val : ℂ)) / (1 - (t.val : ℂ))) *
        macdonaldPowerSumPair q t a (extractP1 b) := by
  unfold macdonaldPowerSumPair
  rw [sum_insertOne _ (fun nu hn => by simp [multiplyP1, hn]), mul_sum]
  apply sum_congr rfl
  intro nu _
  have he : multiplyP1 a (insertOne nu) = a nu := by
    have hn : 1 ∈ (insertOne nu).parts := ((withOne d) nu).property
    rw [multiplyP1, dite_eq_left hn]
    exact congrArg a ((withOne d).left_inv nu)
  rw [he, Z_insertOne, extractP1]
  ring

private lemma evalLast_psum (x : Fin (N + 1) → ℂ) (r : ℕ) :
    evalLast x (psum (Fin (N + 2)) ℂ r) =
      Polynomial.C (eval x (psum (Fin (N + 1)) ℂ r)) + Polynomial.X ^ r := by
  simp only [psum, map_sum, map_pow, eval_X, evalLast, eval₂Hom_X']
  rw [Fin.sum_univ_castSucc]
  simp [← map_sum, ← map_pow]

private lemma evalLast_psumPart (x : Fin (N + 1) → ℂ) (nu : Nat.Partition d) :
    evalLast x (psumPart (Fin (N + 2)) ℂ nu) =
      (nu.parts.map (fun r =>
        Polynomial.C (eval x (psum (Fin (N + 1)) ℂ r)) + Polynomial.X ^ r)).prod := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def, evalLast_psum]

private lemma one_coeff_power_product (p : ℕ → ℂ) (s : Multiset ℕ)
    (hs : ∀ r ∈ s, 0 < r) :
    ((s.map (fun r => Polynomial.C (p r) + Polynomial.X ^ r)).prod).coeff 1 =
      (s.count 1 : ℂ) * ((s.erase 1).map p).prod := by
  -- Each part of size one can supply the linear term. The other factors
  -- supply their constant terms.
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons r s ih =>
    have hr := hs r (Multiset.mem_cons_self _ _)
    have hp (i : ℕ) (hi : i ∈ s) := hs i (Multiset.mem_cons_of_mem hi)
    have hz : ((s.map (fun r => Polynomial.C (p r) + Polynomial.X ^ r)).prod).coeff 0 =
        (s.map p).prod := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro i hi
      simp [zero_pow (hp i hi).ne']
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_one,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
      show 0 ≠ r from hr.ne, hz, ih hp]
    by_cases h : r = 1
    · subst r
      simp only [ite_true, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one,
        Multiset.erase_cons_head]
      by_cases hmem : 1 ∈ s
      · rw [← Multiset.prod_map_erase (f := p) hmem]
        simp
        ring
      · simp [Multiset.count_eq_zero.mpr hmem]
    · simp [h, Ne.symm h, Multiset.erase_cons_tail]
      ring

private lemma coeff_one_sumPowers (x : Fin (N + 1) → ℂ) (b : Nat.Partition (d + 1) → ℂ) :
    (evalLast x (sumPowers (N + 1) b)).coeff 1 =
      eval x (sumPowers N (extractP1 b)) := by
  simp only [sumPowers, map_sum, ← C_mul', map_mul]
  have hC (c : ℂ) : evalLast x (C c) = Polynomial.C c := eval₂Hom_C _ _ _
  simp only [hC]
  change (∑ nu, Polynomial.C (b nu) * evalLast x (psumPart (Fin (N + 2)) ℂ nu)).coeff 1 =
    ∑ nu, eval x (C (extractP1 b nu)) * eval x (psumPart (Fin (N + 1)) ℂ nu)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, evalLast_psumPart, eval_C]
  have hc (nu : Nat.Partition (d + 1)) := one_coeff_power_product
    (fun r => eval x (psum (Fin (N + 1)) ℂ r)) nu.parts (fun _ => nu.parts_pos)
  simp_rw [hc]
  rw [sum_insertOne _ (fun nu hn => by simp [Multiset.count_eq_zero.mpr hn])]
  apply sum_congr rfl
  intro nu _
  simp only [insertOne, extractP1, Multiset.count_cons_self, Multiset.erase_cons_head,
    psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def]
  ring

private lemma restrict_sumPowers (M N : ℕ) (hNM : N ≤ M) (a : Nat.Partition d → ℂ) :
    restrictVariables ℂ M N (sumPowers M a) = sumPowers N a := by
  -- Every part is positive, so setting a coordinate to zero drops its power.
  have hpsum (r : ℕ) (hr : 0 < r) :
      restrictVariables ℂ M N (psum (Fin (M + 1)) ℂ r) = psum (Fin (N + 1)) ℂ r := by
    simp only [psum, map_sum, map_pow]
    simp only [restrictVariables, bind₁_X_right]
    change (∑ i : Fin (M + 1), (if h : i.val < N + 1 then X (R := ℂ) (⟨i.val, h⟩ : Fin (N + 1)) else 0) ^ r) = _
    simp_rw [apply_dite (fun z : MvPolynomial (Fin (N + 1)) ℂ => z ^ r), zero_pow hr.ne']
    rw [sum_dite]
    simp only [sum_const_zero, add_zero]
    symm
    let s : Finset (Fin (M + 1)) := univ.filter (fun i => i.val < N + 1)
    let e : Fin (N + 1) ≃ s :=
      ⟨fun i => ⟨i.castLE (by omega), mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩,
       fun i => ⟨i.val.val, (mem_filter.mp i.property).2⟩,
       fun i => Fin.ext rfl, fun i => Subtype.ext (Fin.ext rfl)⟩
    exact Fintype.sum_equiv e (fun i => X (R := ℂ) i ^ r)
      (fun i => X (R := ℂ) (⟨i.val.val, (mem_filter.mp i.property).2⟩ : Fin (N + 1)) ^ r) (fun _ => rfl)

  simp only [sumPowers, map_sum, map_smul, psumPart, map_multiset_prod, Multiset.map_map]
  apply sum_congr rfl
  intro nu _
  congr 2
  apply Multiset.map_congr rfl
  intro r hr
  exact hpsum r (nu.parts_pos hr)

end

end PathLaws.Macdonald
