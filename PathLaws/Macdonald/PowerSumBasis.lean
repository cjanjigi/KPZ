module

public import PathLaws.Macdonald.MonomialBasis

/-! In Borodin–Corwin's “Symmetric functions” subsection of `MacDefSEC`,
line 1052 asserts that the power-sum products span. Lean proves this omitted
spanning assertion by assigning parts to variables and merging parts assigned
to the same variable. The monomial basis at line 1044, formalized by
`exists_monomial_basis`, supplies the dimension used to conclude the basis
result. -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.Macdonald

open MvPolynomial

private def partsList {d : ℕ} (lam : Nat.Partition d) : List ℕ :=
  lam.parts.sort (· ≤ ·)

private lemma coe_partsList {d : ℕ} (lam : Nat.Partition d) :
    ((partsList lam : List ℕ) : Multiset ℕ) = lam.parts := by
  simp [partsList]

private lemma length_partsList {d : ℕ} (lam : Nat.Partition d) :
    (partsList lam).length = lam.parts.card :=
  congrArg Multiset.card (coe_partsList lam)

private lemma partsList_pos {d : ℕ} (lam : Nat.Partition d) (i : Fin (partsList lam).length) :
    0 < (partsList lam).get i := by
  apply lam.parts_pos
  rw [← coe_partsList lam]
  exact List.get_mem _ i

private lemma card_parts_le_degree {d : ℕ} (lam : Nat.Partition d) :
    lam.parts.card ≤ d := by
  calc
    lam.parts.card = (lam.parts.map (fun _ => 1)).sum := by simp
    _ ≤ lam.parts.sum := Multiset.sum_map_le_sum _ fun _ ha => lam.parts_pos ha
    _ = d := lam.parts_sum

private lemma psumPart_eq_prod_get {n d : ℕ} (lam : Nat.Partition d) :
    psumPart (Fin n) ℂ lam = ∏ i : Fin (partsList lam).length,
      psum (Fin n) ℂ ((partsList lam).get i) := by
  rw [psumPart, ← coe_partsList lam]
  change _ = (Finset.univ.val.map (fun i : Fin (partsList lam).length =>
    psum (Fin n) ℂ ((partsList lam).get i))).prod
  rw [Fin.univ_val_map, List.ofFn_comp', List.ofFn_get]
  rfl

private lemma psumPart_mem {N d : ℕ} (lam : Nat.Partition d) :
    psumPart (Fin (N + 1)) ℂ lam ∈ homogeneousSymmetricSubmodule ℂ N d := by
  classical
  change (psumPart (Fin (N + 1)) ℂ lam).IsSymmetric ∧
    (psumPart (Fin (N + 1)) ℂ lam).IsHomogeneous d
  rw [psumPart_eq_prod_get]
  constructor
  · -- Each factor is invariant under variable permutations.
    intro e
    simp only [map_prod, psum_isSymmetric _ _ _ e]
  · -- Each factor has degree equal to its part, and the parts sum to d.
    have hdegree : (∑ i : Fin (partsList lam).length, (partsList lam).get i) = d := by
      change (Finset.univ.val.map (partsList lam).get).sum = d
      rw [Fin.univ_val_map, List.ofFn_get, coe_partsList, lam.parts_sum]
    have hprod := IsHomogeneous.prod Finset.univ
      (fun i => psum (Fin (N + 1)) ℂ ((partsList lam).get i)) (partsList lam).get
      (fun i _ => by
        rw [psum]
        exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X_pow j _)
    exact (congrArg _ hdegree).mp hprod

/-- The exponent produced by assigning each part of a list to one variable. -/
private noncomputable def assignedExponent {k n : ℕ}
    (a : Fin k → ℕ) (f : Fin k → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (f i) (a i)

private lemma coeff_psumPart {n d : ℕ} (lam : Nat.Partition d) (m : Fin n →₀ ℕ) :
    (psumPart (Fin n) ℂ lam).coeff m =
      ((Finset.univ.filter fun f : Fin (partsList lam).length → Fin n =>
        assignedExponent (partsList lam).get f = m).card : ℂ) := by
  classical
  -- Distribute the product over a choice of variable for every part.
  rw [psumPart_eq_prod_get]
  simp only [psum]
  rw [Fintype.prod_sum]
  -- A choice contributes one monomial with the assigned exponent.
  simp only [X_pow_eq_monomial, ← monomial_sum_one,
    coeff_sum, coeff_monomial, Finset.sum_boole]
  rfl

private lemma assignedExponent_support {k n : ℕ} (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (f : Fin k → Fin n) :
    (assignedExponent a f).support = Finset.univ.image f := by
  classical
  ext j
  simp only [Finsupp.mem_support_iff, assignedExponent, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra! hf
    apply h
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (hf i)
  · rintro ⟨i, rfl⟩
    have hle : a i ≤ ∑ x : Fin k, if f x = f i then a x else 0 := by
      calc
        a i = (if f i = f i then a i else 0) := (ite_eq_left rfl).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun x => if f x = f i then a x else 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
    exact Nat.ne_of_gt ((ha i).trans_le hle)

private lemma assignedExponent_apply_of_injective {k n : ℕ} (a : Fin k → ℕ)
    {f : Fin k → Fin n} (hf : Function.Injective f) (i : Fin k) :
    assignedExponent a f (f i) = a i := by
  classical
  simp only [assignedExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, hf.eq_iff]
  exact Finset.sum_ite_eq_of_mem' _ i a (Finset.mem_univ i)

private lemma assignedExponent_parts {d n : ℕ} (lam : Nat.Partition d)
    {f : Fin (partsList lam).length → Fin n} (hf : Function.Injective f) :
    (assignedExponent (partsList lam).get f).support.val.map
      (assignedExponent (partsList lam).get f) = lam.parts := by
  classical
  -- If no parts merge, reading the exponents on the image recovers the original parts.
  rw [assignedExponent_support _ (partsList_pos lam), Finset.image_val_of_injOn hf.injOn,
    Multiset.map_map]
  simp only [Function.comp_def, assignedExponent_apply_of_injective _ hf,
    Fin.univ_val_map, List.ofFn_get, coe_partsList]

private lemma coeff_psumPart_ne_zero_imp {n d : ℕ} (mu : Nat.Partition d)
    (m : Fin n →₀ ℕ) (h : (psumPart (Fin n) ℂ mu).coeff m ≠ 0) :
    m.support.card ≤ mu.parts.card ∧
      (m.support.card = mu.parts.card → m.support.val.map m = mu.parts) := by
  classical
  rw [coeff_psumPart, Nat.cast_ne_zero] at h
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  have hm : assignedExponent (partsList mu).get f = m := (Finset.mem_filter.mp hf).2
  -- Merging parts decreases the number of occupied variables.
  have hs := assignedExponent_support (partsList mu).get (partsList_pos mu) f
  rw [hm] at hs
  constructor
  · rw [hs, ← length_partsList mu]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := f))
  · intro hcard
    have himage : (Finset.univ.image f).card =
        (Finset.univ : Finset (Fin (partsList mu).length)).card := by
      rw [← hs, hcard, Finset.card_univ, Fintype.card_fin, length_partsList]
    have hinj : Function.Injective f := by
      apply Set.injOn_univ.mp
      simpa only [Finset.coe_univ] using (Finset.card_image_iff.mp himage)
    rw [← hm]
    exact assignedExponent_parts mu hinj

private lemma exists_psumPart_coefficient {n d : ℕ} (lam : Nat.Partition d)
    (h : lam.parts.card ≤ n) :
    ∃ m : Fin n →₀ ℕ, m.support.val.map m = lam.parts ∧
      (psumPart (Fin n) ℂ lam).coeff m ≠ 0 := by
  classical
  -- Assign the parts to distinct variables to obtain a nonzero diagonal coefficient.
  let f : Fin (partsList lam).length → Fin n :=
    Fin.castLE (le_trans (length_partsList lam).le h)
  have hf : Function.Injective f := Fin.castLE_injective _
  let m := assignedExponent (partsList lam).get f
  refine ⟨m, assignedExponent_parts lam hf, ?_⟩
  rw [coeff_psumPart, Nat.cast_ne_zero]
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

/-- The power-sum basis from Borodin–Corwin `MacDefSEC`, “Symmetric functions,”
lines 1044–1052, in the stable range. -/
theorem exists_powerSum_basis (N d : ℕ) (hd : d ≤ N + 1) :
    ∃ b : Module.Basis (Nat.Partition d) ℂ (homogeneousSymmetricSubmodule ℂ N d),
      ∀ lam, (b lam : MvPolynomial (Fin (N + 1)) ℂ) =
        MvPolynomial.psumPart (Fin (N + 1)) ℂ lam := by
  classical
  let S := homogeneousSymmetricSubmodule ℂ N d
  let v : Nat.Partition d → S := fun lam => ⟨psumPart (Fin (N + 1)) ℂ lam, psumPart_mem lam⟩
  have hrank (lam : Nat.Partition d) : lam.parts.card ≤ N + 1 :=
    (card_parts_le_degree lam).trans hd
  -- In a putative relation, a partition of maximal length isolates its coefficient.
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro l hl mu
    by_contra hmu
    let active := Finset.univ.filter fun nu => l nu ≠ 0
    have hactive : active.Nonempty := ⟨mu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu⟩⟩
    obtain ⟨lam, hlam, hmax⟩ := Finset.exists_max_image active
      (fun nu => nu.parts.card) hactive
    obtain ⟨m, hm, hc⟩ := exists_psumPart_coefficient lam (hrank lam)
    have hcard : m.support.card = lam.parts.card := by
      simpa only [Multiset.card_map, Finset.card_def] using congrArg Multiset.card hm
    -- Read the coefficient at the exponent that assigns the parts of lam distinctly.
    have hcoeff := congrArg (fun p : S =>
      (p : MvPolynomial (Fin (N + 1)) ℂ).coeff m) hl
    have hsum : (∑ nu, l nu * (psumPart (Fin (N + 1)) ℂ nu).coeff m) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, coeff_sum,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_smul, smul_eq_mul, v] using hcoeff
    rw [Finset.sum_eq_single lam] at hsum
    · exact (mul_ne_zero (Finset.mem_filter.mp hlam).2 hc) hsum
    · intro nu _ hne
      by_cases hl0 : l nu = 0
      · rw [hl0, zero_mul]
      · apply mul_eq_zero.mpr
        right
        by_contra hnu
        -- An equally long partition contributing at m must have the same parts as lam.
        obtain ⟨hle, hparts⟩ := coeff_psumPart_ne_zero_imp nu m hnu
        have hle' := hmax nu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0⟩)
        have heq : m.support.card = nu.parts.card := le_antisymm hle (hle'.trans_eq hcard.symm)
        exact hne (Nat.Partition.ext ((hparts heq).symm.trans hm))
    · exact fun h => (h (Finset.mem_univ lam)).elim
  -- In stable rank the monomial basis is indexed by all partitions of degree d.
  obtain ⟨bmon, _⟩ := exists_monomial_basis N d
  let _ : FiniteDimensional ℂ S := bmon.finiteDimensional_of_finite
  have hdim : Fintype.card (Nat.Partition d) = Module.finrank ℂ S := by
    rw [Module.finrank_eq_card_basis bmon]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv hrank).symm
  exact ⟨Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hdim).ge, fun lam => by
    rw [Module.Basis.mk_apply]⟩

end PathLaws.Macdonald
