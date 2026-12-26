module

public import PathLaws.Macdonald.DualFactorAux
public import PathLaws.Macdonald.DualFactorProduct
import all PathLaws.Macdonald.DualFactorAux
import all PathLaws.Macdonald.DualFactorPieri
import all PathLaws.Macdonald.DualFactorProduct
import all PathLaws.Macdonald.Restriction

/-! The arm–leg norm in the stable power-sum scalar product.
The replacement for Macdonald VI (6.19) uses the one-box Pieri and branching rules. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

private lemma pair_expansion {N d : ℕ} (hd : d ≤ N + 1) (q : QParameter) (t : TParameter)
    {ι : Type*} (s : Finset ι) (shape : ι → QPartition N)
    (hsize : ∀ i ∈ s, partitionSize (shape i) = d)
    (c : ι → ℂ) (lam : QPartition N) (hlam : partitionSize lam = d)
    (a b : Nat.Partition d → ℂ) (hb : sumPowers N b = macdonaldPPoly N q t lam)
    (ha : sumPowers N a = ∑ i ∈ s, c i • macdonaldPPoly N q t (shape i)) :
    macdonaldPowerSumPair q t a b =
      (∑ i ∈ s, if shape i = lam then c i else 0) * macdonaldPowerSumPair q t b b := by
  -- Choose power-sum coordinates for each term and lift the expansion by injectivity.
  let A (i : {i // i ∈ s}) := (coords_exists hd q t (shape i.val) (hsize i.val i.property)).choose
  have hA (i : {i // i ∈ s}) :
      sumPowers N (A i) = macdonaldPPoly N q t (shape i.val) :=
    (coords_exists hd q t (shape i.val) (hsize i.val i.property)).choose_spec
  have hs : a = fun nu => ∑ i ∈ s.attach, c i.val * A i nu := by
    apply sumPowers_injective hd
    rw [ha, ← sum_attach s]
    unfold sumPowers
    simp_rw [← hA, sumPowers, smul_sum, smul_smul, sum_smul]
    exact sum_comm
  rw [hs, macdonaldPowerSumPair, ← sum_attach s, sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, ← mul_sum]
  have hp : (∑ nu, A i nu * (b nu * macdonaldZ q t nu)) =
      macdonaldPowerSumPair q t (A i) b :=
    sum_congr rfl fun nu _ => (mul_assoc _ _ _).symm
  rw [hp]
  -- Orthogonality leaves only the matching shape.
  by_cases he : shape i.val = lam
  · have he' : A i = b := sumPowers_injective hd (by rw [hA, hb, he])
    simp [he, he']
  · have hm := macdonaldPPoly_monic_eigen N q t (shape i.val)
    have hl := macdonaldPPoly_monic_eigen N q t lam
    rw [← hA i] at hm
    rw [← hb] at hl
    have hz := macdonaldPowerSumPair_eq_zero_of_ne N d hd q t (shape i.val) lam
      (hsize i.val i.property) hlam he (A i) b hm.1 hl.1 hm.2 hl.2
    simp [hz, he]

private lemma pair_comm (q : QParameter) (t : TParameter) {d : ℕ}
    (a b : Nat.Partition d → ℂ) :
    macdonaldPowerSumPair q t a b = macdonaldPowerSumPair q t b a := by
  unfold macdonaldPowerSumPair
  exact sum_congr rfl fun nu _ => by rw [mul_comm (a nu) (b nu)]

private lemma one_box_norm_recurrence {N d : ℕ} (hd : d + 1 ≤ N + 1)
    (q : QParameter) (t : TParameter) (mu : QPartition N) (hmu : partitionSize mu = d)
    (i : Fin (N + 1)) (hi : i ∈ addableRows mu)
    (a : Nat.Partition d → ℂ) (ha : sumPowers N a = macdonaldPPoly N q t mu)
    (b : Nat.Partition (d + 1) → ℂ)
    (hb : sumPowers N b = macdonaldPPoly N q t (addBoxPartition mu i hi)) :
    verticalPieriWeight q t mu.val {i} * macdonaldPowerSumPair q t b b =
      ((1 - (q.val : ℂ)) / (1 - (t.val : ℂ))) *
      macdonaldPsi q t mu.val (padPartition N (N + 1) (addBoxPartition mu i hi)).val
        (interlaces_addBox mu i hi) * macdonaldPowerSumPair q t a a := by
  let lam := addBoxPartition mu i hi
  let up := padPartition N (N + 1) lam
  have hlam : partitionSize lam = d + 1 := by
    dsimp only [lam]
    rw [size_addBox, hmu]
  have hup : partitionSize up = d + 1 := (size_pad_succ lam).trans hlam
  -- Zero restriction transfers the upper-rank coordinates to the original rank.
  obtain ⟨b', hb'⟩ := coords_exists (N := N + 1) (by omega : d + 1 ≤ N + 1 + 1) q t up hup
  have hrestrict : restrictVariables ℂ (N + 1) N (macdonaldPPoly (N + 1) q t up) =
      macdonaldPPoly N q t lam := by
    rw [restrictVariables_macdonaldPPoly (N + 1) N (by omega)]
    have hz (j : Fin (N + 2)) (hj : N < j.val) : up.val j = 0 := by
      have hj' : j = Fin.last (N + 1) := Fin.ext (by simp; omega)
      dsimp only [up]
      rw [pad_succ_val, hj', Fin.snoc_last]
    rw [ite_eq_left hz]
    congr 1
    apply Subtype.ext
    funext j
    rw [OpenMathHelpers.padPartition_apply_of_le (N + 1) N up j (by omega)]
    change (padPartition N (N + 1) lam).val j.castSucc = _
    rw [pad_succ_val, Fin.snoc_castSucc]
  have he : b' = b := sumPowers_injective hd (by
    rw [← restrict_sumPowers (N + 1) N (by omega), hb', hrestrict, hb])
  rw [he] at hb'
  -- The vertical expansion evaluates the left side of the adjoint identity.
  let v := addableRows mu
  have hv := pair_expansion hd q t v.attach (fun j => addBoxPartition mu j.val j.property)
    (fun j _ => (size_addBox mu j.val j.property).trans (congrArg (· + 1) hmu))
    (fun j => verticalPieriWeight q t mu.val {j.val}) lam hlam (multiplyP1 a) b hb
    (by rw [sumPowers_multiplyP1, ha, one_box_vertical_all])
  have hv' : (∑ j ∈ v.attach, if addBoxPartition mu j.val j.property = lam
      then verticalPieriWeight q t mu.val {j.val} else 0) = verticalPieriWeight q t mu.val {i} := by
    rw [sum_eq_single_of_mem (⟨i, hi⟩ : {j // j ∈ v}) (mem_attach _ _)]
    · simp [lam]
    · intro j _ hne
      exact ite_eq_right (fun he => hne (addBox_injective mu he))
  rw [hv'] at hv
  -- In the branching sum, extracting degree one in the last variable evaluates
  -- the adjoint side. Orthogonality retains the specified lower row.
  let s := (partitionsOfSize N d).filter (fun nu => Interlaces nu.val up.val)
  have hs : mu ∈ s := mem_filter.mpr ⟨mem_partitionsOfSize.mpr hmu, interlaces_addBox mu i hi⟩
  have hh := pair_expansion (show d ≤ N + 1 by omega) q t s.attach (fun j => j.val)
    (fun j _ => mem_partitionsOfSize.mp (mem_filter.mp j.property).1)
    (fun j => macdonaldPsi q t j.val.val up.val (mem_filter.mp j.property).2) mu hmu
    (extractP1 b) a ha (by
      apply MvPolynomial.funext
      intro x
      rw [← coeff_one_sumPowers, hb', coeff_one_branching q t up hup]
      simp only [map_sum, ← C_mul', map_mul, eval_C, s])
  have hh' : (∑ j ∈ s.attach, if j.val = mu
      then macdonaldPsi q t j.val.val up.val (mem_filter.mp j.property).2 else 0) =
        macdonaldPsi q t mu.val up.val (interlaces_addBox mu i hi) := by
    rw [sum_eq_single_of_mem (⟨mu, hs⟩ : {j // j ∈ s}) (mem_attach _ _)]
    · simp
    · intro j _ hne
      exact ite_eq_right (fun he => hne (Subtype.ext he))
  rw [hh'] at hh
  rw [pair_multiplyP1, pair_comm q t a, hh, ← mul_assoc] at hv
  exact hv.symm

private lemma exists_addBox_of_pos {N : ℕ} (lam : QPartition N)
    (hlam : 0 < partitionSize lam) :
    ∃ (mu : QPartition N) (i : Fin (N + 1)) (hi : i ∈ addableRows mu),
      addBoxPartition mu i hi = lam := by
  -- Remove a box from the last nonempty row.
  let s := univ.filter (fun i : Fin (N + 1) => 0 < lam.val i)
  have hs : s.Nonempty := by
    by_contra h
    have he : ∀ i, lam.val i = 0 := fun i => Nat.eq_zero_of_not_pos
      (fun hpos => h ⟨i, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩)
    simp [partitionSize, he] at hlam
  let i := s.max' hs
  have hi := (mem_filter.mp (max'_mem s hs)).2
  let m (j : Fin (N + 1)) := lam.val j - if j = i then 1 else 0
  have hm : Antitone m := by
    intro a b hab
    by_cases h : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        rfl
      · have hz : lam.val b = 0 := Nat.eq_zero_of_not_pos (fun h =>
          hb (le_antisymm (le_max' s b (mem_filter.mpr ⟨mem_univ _, h⟩)) hab))
        simp [m, hb, hz]
    · simpa [m, h] using (Nat.sub_le (lam.val b) (if b = i then 1 else 0)).trans
        (lam.property hab)
  let mu : QPartition N := ⟨m, hm⟩
  have he : addBox mu i = lam.val := by
    funext j
    by_cases hj : j = i
    · subst j
      have hp : 0 < lam.val i := hi
      simp [addBox, verticalPieriParts, mu, m, Nat.sub_add_cancel hp]
    · simp [addBox, verticalPieriParts, mu, m, hj]
  have ha : i ∈ addableRows mu := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [he]
    exact lam.property
  exact ⟨mu, i, ha, Subtype.ext he⟩

/-- The arm-leg factor of Macdonald VI (6.19) gives the inverse
power-sum squared norm in Borodin–Corwin `MacSymFnSec`. -/
theorem macdonaldB_mul_powerSumPair_self (N d : ℕ) (hd : d ≤ N + 1)
    (q : QParameter) (t : TParameter) (lam : QPartition N) (hlam : partitionSize lam = d) :
    ∃ a : Nat.Partition d → ℂ,
      (∑ nu, a nu • MvPolynomial.psumPart (Fin (N + 1)) ℂ nu) = macdonaldPPoly N q t lam ∧
      macdonaldB N q t lam * macdonaldPowerSumPair q t a a = 1 := by
  -- The empty shape has unit arm–leg product and unit norm.
  induction d generalizing lam with
  | zero =>
    have he : lam = ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
      apply Subtype.ext
      funext i
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f := lam.val) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans_eq hlam)
    refine ⟨fun _ => 1, ?_, ?_⟩
    · rw [he, macdonaldPPoly_empty]
      simp [psumPart]
    · simp [he, macdonaldB, macdonaldPowerSumPair, macdonaldZ]
  | succ d ih =>
    -- Remove a box and compare the scalar-product and arm–leg recurrences.
    obtain ⟨mu, i, hi, rfl⟩ := exists_addBox_of_pos lam (by omega)
    have hmu : partitionSize mu = d := by
      rw [size_addBox] at hlam
      omega
    obtain ⟨a, ha, hnorm⟩ := ih (by omega) mu hmu
    obtain ⟨b, hb⟩ := coords_exists hd q t (addBoxPartition mu i hi) hlam
    refine ⟨b, hb, ?_⟩
    have hrec := one_box_norm_recurrence hd q t mu hmu i hi a ha b hb
    have hprod := one_box_product_ratio q t mu i hi
    let K := verticalPieriWeight q t mu.val {i}
    have hK : K ≠ 0 := vertical_one_ne q t mu i hi
    apply mul_left_cancel₀ hK
    calc
      K * (macdonaldB N q t (addBoxPartition mu i hi) * macdonaldPowerSumPair q t b b) =
          ((1 - (q.val : ℂ)) / (1 - (t.val : ℂ))) *
            (macdonaldPsi q t mu.val (padPartition N (N + 1) (addBoxPartition mu i hi)).val
              (interlaces_addBox mu i hi) * macdonaldB N q t (addBoxPartition mu i hi)) *
            macdonaldPowerSumPair q t a a := by
              rw [mul_left_comm]
              change _ * (verticalPieriWeight q t mu.val {i} * _) = _
              rw [hrec]
              ring
      _ = K * 1 := by
        rw [hprod]
        have hq : 1 - (q.val : ℂ) ≠ 0 := by
          simpa using one_sub_qt_ne q t 1 0 (Or.inl one_ne_zero)
        have ht : 1 - (t.val : ℂ) ≠ 0 := by
          simpa using one_sub_qt_ne q t 0 1 (Or.inr one_ne_zero)
        have he : ((1 - (q.val : ℂ)) / (1 - (t.val : ℂ))) *
            ((1 - (t.val : ℂ)) / (1 - (q.val : ℂ))) = 1 := by field_simp
        rw [← mul_assoc, ← mul_assoc, he, one_mul, mul_assoc, hnorm, mul_one]

end

end PathLaws.Macdonald
