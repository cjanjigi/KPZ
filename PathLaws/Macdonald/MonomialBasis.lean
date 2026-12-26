module

public import PathLaws.Macdonald.Defs

/-! Borodin–Corwin `MacSymFnSec` asserts the finite monomial basis. Here we derive
it by disjoint orbit supports and grouping coefficients, using Mathlib’s orbit sum
`MvPolynomial.msymm` and its symmetry lemma. -/

@[expose] public section


open scoped BigOperators Classical

namespace PathLaws.Macdonald

namespace OpenMathHelpers

/-- The nonzero values occurring in a finitely supported function, with multiplicities. -/
private def nzParts {n : ℕ} (f : Fin n →₀ ℕ) : Multiset ℕ :=
  f.support.val.map fun i => f i

/-- All values occurring in a finitely supported function, including zeros. -/
private def fullParts {n : ℕ} (f : Fin n →₀ ℕ) : Multiset ℕ :=
  Finset.univ.val.map fun i => f i

private lemma filter_fullParts {n : ℕ} (f : Fin n →₀ ℕ) :
    (fullParts f).filter (fun a => a ≠ 0) = nzParts f := by
  classical
  have hs' : f.support = Finset.univ.filter (fun i => f i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finsupp.mem_support_iff]
  have hs : Multiset.filter (fun i => f i ≠ 0) Finset.univ.val = f.support.val := by
    rw [hs']
    rfl
  simp only [fullParts, nzParts, Multiset.filter_map, Function.comp_def]
  rw [hs]

private lemma sum_support {n : ℕ} (f : Fin n →₀ ℕ) :
    (∑ i ∈ f.support, f i) = ∑ i, f i := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simpa only [Finsupp.mem_support_iff, not_not] using hi

private lemma sum_nzParts {n : ℕ} (f : Fin n →₀ ℕ) :
    (nzParts f).sum = ∑ i, f i := by
  classical
  change (∑ i ∈ f.support, f i) = ∑ i, f i
  exact sum_support f

private lemma weight_one_eq_sum {n : ℕ} (f : Fin n →₀ ℕ) :
    (Finsupp.weight (1 : Fin n → ℕ) f) = ∑ i, f i := by
  classical
  rw [Finsupp.weight]
  change (Finsupp.linearCombination ℕ (1 : Fin n → ℕ)) f = ∑ i, f i
  rw [Finsupp.linearCombination_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  exact sum_support f

private lemma card_nzParts_le {n : ℕ} (f : Fin n →₀ ℕ) :
    (nzParts f).card ≤ n := by
  classical
  calc
    (nzParts f).card = f.support.card := by simp [nzParts]
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by simp

/-- The partition associated with a degree-`d` exponent vector. -/
private def partitionOfExp {n d : ℕ} (f : Fin n →₀ ℕ) (hf : ∑ i, f i = d) :
    Nat.Partition d where
  parts := nzParts f
  parts_pos := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
    have hi' : i ∈ f.support := hi
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
  parts_sum := (sum_nzParts f).trans hf

private lemma partitionOfExp_card_le {n d : ℕ} (f : Fin n →₀ ℕ) (hf : ∑ i, f i = d) :
    (partitionOfExp f hf).parts.card ≤ n := by
  exact card_nzParts_le f

private lemma partition_ext_parts {d : ℕ} {a b : Nat.Partition d}
    (h : a.parts = b.parts) : a = b := by
  exact Nat.Partition.ext h

private lemma filter_ne_zero_add_filter_eq_zero (s : Multiset ℕ) :
    s.filter (fun a => a ≠ 0) + s.filter (fun a => a = 0) = s := by
  simpa using (Multiset.filter_add_not (p := fun a : ℕ => a ≠ 0) s)

private lemma filter_eq_zero_eq_replicate (s : Multiset ℕ) :
    s.filter (fun a => a = 0) =
      Multiset.replicate (s.filter (fun a => a = 0)).card 0 := by
  simpa [Multiset.count_eq_card_filter_eq, eq_comm] using
    (Multiset.filter_eq' s 0)

private lemma multiset_eq_of_card_eq_of_filter_ne_zero_eq {s t : Multiset ℕ}
    (hc : s.card = t.card)
    (h : s.filter (fun a => a ≠ 0) = t.filter (fun a => a ≠ 0)) : s = t := by
  have hcs := congrArg Multiset.card (filter_ne_zero_add_filter_eq_zero s)
  have hct := congrArg Multiset.card (filter_ne_zero_add_filter_eq_zero t)
  simp only [Multiset.card_add] at hcs hct
  have hc' : (s.filter (fun a => a ≠ 0)).card =
      (t.filter (fun a => a ≠ 0)).card := by rw [h]
  have hz : (s.filter (fun a => a = 0)).card =
      (t.filter (fun a => a = 0)).card := by omega
  have hz' : s.filter (fun a => a = 0) = t.filter (fun a => a = 0) := by
    rw [filter_eq_zero_eq_replicate s, filter_eq_zero_eq_replicate t, hz]
  calc
    s = s.filter (fun a => a ≠ 0) + s.filter (fun a => a = 0) :=
      (filter_ne_zero_add_filter_eq_zero s).symm
    _ = t.filter (fun a => a ≠ 0) + s.filter (fun a => a = 0) := by rw [h]
    _ = t.filter (fun a => a ≠ 0) + t.filter (fun a => a = 0) := by rw [hz']
    _ = t := filter_ne_zero_add_filter_eq_zero t

private lemma fullParts_eq_of_nzParts_eq {n : ℕ} {f g : Fin n →₀ ℕ}
    (h : nzParts f = nzParts g) : fullParts f = fullParts g := by
  classical
  apply multiset_eq_of_card_eq_of_filter_ne_zero_eq
  · simp [fullParts]
  · rw [filter_fullParts, filter_fullParts]
    exact h

private lemma count_fullParts {n : ℕ} (f : Fin n →₀ ℕ) (a : ℕ) :
    Multiset.count a (fullParts f) =
      (Finset.univ.filter (fun i => f i = a)).card := by
  classical
  calc
    Multiset.count a (fullParts f) =
        (Multiset.filter (fun b => a = b) (fullParts f)).card := by
      rw [Multiset.count_eq_card_filter_eq]
    _ = (Multiset.filter (fun i => a = f i) Finset.univ.val).card := by
      simp only [fullParts, Multiset.filter_map, Function.comp_def,
        Multiset.card_map]
    _ = (Finset.univ.filter (fun i => a = f i)).card := rfl
    _ = (Finset.univ.filter (fun i => f i = a)).card := by
      apply congrArg Finset.card
      ext i
      simp [eq_comm]

private lemma card_fiber_fullParts {n : ℕ} (f : Fin n →₀ ℕ) (a : ℕ) :
    Fintype.card {i // f i = a} = Multiset.count a (fullParts f) := by
  classical
  rw [Fintype.card_subtype, count_fullParts]

private lemma exists_equiv_comp_of_nzParts_eq {n : ℕ} {f g : Fin n →₀ ℕ}
    (h : nzParts f = nzParts g) :
    ∃ e : Fin n ≃ Fin n, ∀ i, g i = f (e i) := by
  classical
  -- Equal multisets give equally sized fibers, including the zero fiber.
  have hf : fullParts f = fullParts g := fullParts_eq_of_nzParts_eq h
  have hcard (a : ℕ) :
      Fintype.card {i // g i = a} = Fintype.card {i // f i = a} := by
    rw [card_fiber_fullParts, card_fiber_fullParts, hf]
  let evalue : (a : ℕ) → {i // g i = a} ≃ {i // f i = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let e : Fin n ≃ Fin n :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight evalue).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨e, ?_⟩
  intro i
  have hi := (evalue (g i) ⟨i, rfl⟩).property
  have hei : e i = ((evalue (g i) ⟨i, rfl⟩ : {j // f j = g i}) : Fin n) := rfl
  rw [hei]
  exact hi.symm

private lemma fullParts_eq_ofFn {n : ℕ} (f : Fin n →₀ ℕ) :
    fullParts f = ((List.ofFn fun i : Fin n => f i : List ℕ) : Multiset ℕ) := by
  classical
  simp [fullParts, List.ofFn_eq_map]

/-- Every partition with at most `n` parts occurs as the nonzero exponents of
some exponent vector in `n` variables. -/
private lemma exists_nzParts_eq {n d : ℕ} (lam : Nat.Partition d)
    (h : lam.parts.card ≤ n) :
    ∃ f : Fin n →₀ ℕ, nzParts f = lam.parts := by
  classical
  let l : List ℕ := lam.parts.sort (· ≤ ·)
  have hl : (l : Multiset ℕ) = lam.parts := by
    simp [l]
  have hln : l.length ≤ n := by
    simpa [l] using h
  let L : List ℕ := l ++ List.replicate (n - l.length) 0
  have hL : L.length = n := by
    simp only [L, List.length_append, List.length_replicate]
    omega
  let f0 : Fin n → ℕ := fun i => L.get (Fin.cast hL.symm i)
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm f0
  have hf_apply (i : Fin n) : f i = f0 i := by
    simp [f]
  have hlist : List.ofFn f0 = L := by
    apply List.ext_get
    · simp [hL]
    · intro i hi hi'
      simp [f0]
  have hfull : fullParts f = (L : Multiset ℕ) := by
    calc
      fullParts f = ((List.ofFn fun i : Fin n => f i : List ℕ) : Multiset ℕ) :=
        fullParts_eq_ofFn f
      _ = ((List.ofFn f0 : List ℕ) : Multiset ℕ) := by
        simp only [hf_apply]
      _ = (L : Multiset ℕ) := by rw [hlist]
  have hlpos : ∀ a ∈ (l : Multiset ℕ), a ≠ 0 := by
    intro a ha
    have ha' : a ∈ lam.parts := by rwa [← hl]
    exact Nat.ne_of_gt (lam.parts_pos ha')
  have hlfilter : (l : Multiset ℕ).filter (fun a => a ≠ 0) = (l : Multiset ℕ) :=
    Multiset.filter_eq_self.mpr hlpos
  refine ⟨f, ?_⟩
  calc
    nzParts f = (fullParts f).filter (fun a => a ≠ 0) :=
      (filter_fullParts f).symm
    _ = (L : Multiset ℕ).filter (fun a => a ≠ 0) := by rw [hfull]
    _ = (l : Multiset ℕ).filter (fun a => a ≠ 0) := by simp [L]
    _ = (l : Multiset ℕ) := hlfilter
    _ = lam.parts := hl

/-- A chosen exponent vector representing a partition. -/
private noncomputable def repr {n d : ℕ} (lam : Nat.Partition d)
    (h : lam.parts.card ≤ n) : Fin n →₀ ℕ :=
  Classical.choose (exists_nzParts_eq lam h)

private lemma nzParts_repr {n d : ℕ} (lam : Nat.Partition d)
    (h : lam.parts.card ≤ n) : nzParts (repr lam h) = lam.parts := by
  exact Classical.choose_spec (exists_nzParts_eq lam h)

/-- Renaming by an equivalence transports coefficients in the same way. -/
private lemma coeff_rename_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    (p : MvPolynomial (Fin n) ℂ) (f : Fin n →₀ ℕ) :
    (MvPolynomial.rename e p).coeff (Finsupp.equivMapDomain e f) = p.coeff f := by
  simpa only [Finsupp.equivMapDomain_eq_mapDomain] using
    MvPolynomial.coeff_rename_mapDomain e e.injective p f

/-- Coefficients of a symmetric polynomial are constant on exponent vectors
having the same nonzero parts. -/
private lemma coeff_eq_of_nzParts_eq {n : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : p.IsSymmetric)
    {f g : Fin n →₀ ℕ} (h : nzParts f = nzParts g) :
    p.coeff g = p.coeff f := by
  classical
  -- Transport the coefficient along the permutation and use symmetry.
  obtain ⟨e, he⟩ := exists_equiv_comp_of_nzParts_eq h
  have hg : g = Finsupp.equivMapDomain e.symm f := by
    ext i
    simpa using he i
  calc
    p.coeff g = (MvPolynomial.rename e.symm p).coeff g := by
      rw [hp e.symm]
    _ = p.coeff f := by
      rw [hg]
      exact OpenMathHelpers.coeff_rename_equiv e.symm p f

private lemma prod_map_X_eq_monomial {n : ℕ} (s : Multiset (Fin n)) :
    (s.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)).prod =
      MvPolynomial.monomial s.toFinsupp (1 : ℂ) := by
  classical
  rw [Finset.prod_multiset_map_count]
  simpa only [Multiset.toFinsupp_support, Multiset.toFinsupp_apply] using
    (MvPolynomial.prod_X_pow_eq_monomial (R := ℂ) (s := s.toFinsupp))

private lemma coeff_prod_map_X {n : ℕ} (s : Multiset (Fin n)) (f : Fin n →₀ ℕ) :
    (s.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)).prod.coeff f =
      if f = s.toFinsupp then 1 else 0 := by
  classical
  rw [prod_map_X_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : s.toFinsupp = f
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma ofSym_parts_eq_nzParts {n d : ℕ} (s : Sym (Fin n) d) :
    (Nat.Partition.ofSym s).parts = nzParts s.1.toFinsupp := by
  rfl

/-- Coefficients of a monomial symmetric polynomial. -/
private lemma coeff_msymm {n d : ℕ} (lam : Nat.Partition d) (f : Fin n →₀ ℕ) :
    (MvPolynomial.msymm (Fin n) ℂ lam).coeff f =
      if nzParts f = lam.parts then 1 else 0 := by
  classical
  -- The defining sum contains exactly one copy of each exponent vector in the orbit.
  simp [MvPolynomial.msymm, nzParts, eq_comm]
  simp_rw [OpenMathHelpers.coeff_prod_map_X]
  by_cases h : lam.parts = Multiset.map (fun i => f i) f.support.val
  · simp only [h, ↓reduceIte]
    have h' : nzParts f = lam.parts := h.symm
    have hd : ∑ i, f i = d := by
      rw [← OpenMathHelpers.sum_nzParts f, h']
      exact lam.parts_sum
    let s0 : Multiset (Fin n) := Finsupp.toMultiset f
    have hs0 : s0.toFinsupp = f := by
      simp [s0]
    have hs0card : s0.card = d := by
      calc
        s0.card = ∑ i, f i := by
          simp [s0, Finsupp.toMultiset]
        _ = d := hd
    symm
    refine (Finset.sum_eq_single (s := Finset.univ) ?_ ?_ ?_).trans ?_
    · refine ⟨⟨s0, hs0card⟩, ?_⟩
      apply OpenMathHelpers.partition_ext_parts
      calc
        (Nat.Partition.ofSym (⟨s0, hs0card⟩ : Sym (Fin n) d)).parts =
            nzParts s0.toFinsupp :=
          OpenMathHelpers.ofSym_parts_eq_nzParts _
        _ = nzParts f := by rw [hs0]
        _ = lam.parts := h.symm
    · intro b hb hne
      split_ifs with hbf
      · exfalso
        apply hne
        apply Subtype.ext
        apply Subtype.ext
        have heq : (↑↑b : Multiset (Fin n)).toFinsupp = s0.toFinsupp := by
          rw [hs0]
          exact hbf.symm
        ext i
        have hi := congrArg (fun g : Fin n →₀ ℕ => g i) heq
        simpa using hi
      · rfl
    · intro hnot
      simp at hnot
    · simp [hs0]
  · simp only [h, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    apply ite_eq_right_iff.mpr
    intro hcf
    exfalso
    apply h
    change lam.parts = nzParts f
    calc
      lam.parts = (Nat.Partition.ofSym (↑c : Sym (Fin n) d)).parts :=
        congrArg Nat.Partition.parts c.property.symm
      _ = nzParts (↑c : Sym (Fin n) d).1.toFinsupp :=
        OpenMathHelpers.ofSym_parts_eq_nzParts _
      _ = nzParts f := by
        rw [hcf]
        rfl

private lemma sum_ite_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (l : ι → ℂ) :
    (∑ x, if x = a then l x else 0) = l a := by
  exact Finset.sum_ite_eq_of_mem' Finset.univ a l (Finset.mem_univ a)

private lemma msymm_homogeneous {n d : ℕ} (lam : Nat.Partition d) :
    (MvPolynomial.msymm (Fin n) ℂ lam).IsHomogeneous d := by
  intro f hf
  have hc : (MvPolynomial.msymm (Fin n) ℂ lam).coeff f ≠ 0 := by
    simpa only [MvPolynomial.mem_support_iff] using hf
  have hparts : nzParts f = lam.parts := by
    by_contra h
    exact hc (by simp [coeff_msymm, h])
  rw [weight_one_eq_sum]
  calc
    ∑ i, f i = (nzParts f).sum := (sum_nzParts f).symm
    _ = lam.parts.sum := by rw [hparts]
    _ = d := lam.parts_sum

end OpenMathHelpers

/-- The monomial basis in Borodin–Corwin `MacSymFnSec` at every finite rank. -/
theorem exists_monomial_basis (N d : ℕ) :
    ∃ b : Module.Basis {lam : Nat.Partition d // lam.parts.card ≤ N + 1} ℂ
      (homogeneousSymmetricSubmodule ℂ N d),
      ∀ lam, (b lam : MvPolynomial (Fin (N + 1)) ℂ) =
        MvPolynomial.msymm (Fin (N + 1)) ℂ lam.1 := by
  classical
  let I := {lam : Nat.Partition d // lam.parts.card ≤ N + 1}
  let S := homogeneousSymmetricSubmodule ℂ N d
  let w : I → MvPolynomial (Fin (N + 1)) ℂ := fun lam =>
    MvPolynomial.msymm (Fin (N + 1)) ℂ lam.1
  let v : I → S := fun lam =>
    ⟨MvPolynomial.msymm (Fin (N + 1)) ℂ lam.1, by
      change (MvPolynomial.msymm (Fin (N + 1)) ℂ lam.1).IsSymmetric ∧
        (MvPolynomial.msymm (Fin (N + 1)) ℂ lam.1).IsHomogeneous d
      constructor
      · exact MvPolynomial.msymm_isSymmetric (σ := Fin (N + 1)) (R := ℂ) lam.1
      · exact OpenMathHelpers.msymm_homogeneous lam.1⟩
  -- Distinct partitions have disjoint monomial supports, so a representative isolates each term.
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro l hl lam
    let r : Fin (N + 1) →₀ ℕ := OpenMathHelpers.repr lam.1 lam.2
    have hr : OpenMathHelpers.nzParts r = lam.1.parts := by
      exact OpenMathHelpers.nzParts_repr lam.1 lam.2
    have hiff (mu : I) : OpenMathHelpers.nzParts r = mu.1.parts ↔ mu = lam := by
      constructor
      · intro h
        apply Subtype.ext
        exact OpenMathHelpers.partition_ext_parts (h.symm.trans hr)
      · intro h
        subst mu
        exact hr
    have hc := congrArg
      (fun q : S => (q : MvPolynomial (Fin (N + 1)) ℂ).coeff r) hl
    have hc' : (∑ x : I, if x = lam then l x else 0) = 0 := by
      simpa [v, OpenMathHelpers.coeff_msymm, hiff] using hc
    rw [OpenMathHelpers.sum_ite_eq_self] at hc'
    exact hc'
  -- Group coefficients by their exponent multisets; symmetry makes each group constant.
  have hsp : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    let a : I → ℂ := fun lam =>
      (p : MvPolynomial (Fin (N + 1)) ℂ).coeff
        (OpenMathHelpers.repr lam.1 lam.2)
    have hpeq : (p : MvPolynomial (Fin (N + 1)) ℂ) =
        ∑ lam : I, a lam • w lam := by
      ext f
      by_cases hfd : (∑ i, f i) = d
      · let mu0 : Nat.Partition d := OpenMathHelpers.partitionOfExp f hfd
        have hcard : mu0.parts.card ≤ N + 1 := by
          exact OpenMathHelpers.partitionOfExp_card_le f hfd
        let lam0 : I := ⟨mu0, hcard⟩
        have hf0 : OpenMathHelpers.nzParts f = lam0.1.parts := by
          rfl
        have hr0 : OpenMathHelpers.nzParts (OpenMathHelpers.repr lam0.1 lam0.2) =
            lam0.1.parts := OpenMathHelpers.nzParts_repr lam0.1 lam0.2
        have hiff (mu : I) : OpenMathHelpers.nzParts f = mu.1.parts ↔ mu = lam0 := by
          constructor
          · intro h
            apply Subtype.ext
            exact OpenMathHelpers.partition_ext_parts (h.symm.trans hf0)
          · intro h
            subst mu
            exact hf0
        have hsum : (∑ lam : I, a lam • w lam).coeff f = a lam0 := by
          have hsum0 : (∑ lam : I, a lam • w lam).coeff f =
              ∑ mu : I, if mu = lam0 then a mu else 0 := by
            simp [w, OpenMathHelpers.coeff_msymm, hiff]
          exact hsum0.trans (OpenMathHelpers.sum_ite_eq_self lam0 a)
        calc
          (p : MvPolynomial (Fin (N + 1)) ℂ).coeff f =
              (p : MvPolynomial (Fin (N + 1)) ℂ).coeff
                (OpenMathHelpers.repr lam0.1 lam0.2) := by
            exact OpenMathHelpers.coeff_eq_of_nzParts_eq p.property.1
              (hr0.trans hf0.symm)
          _ = a lam0 := rfl
          _ = (∑ lam : I, a lam • w lam).coeff f := hsum.symm
      · have hpc : (p : MvPolynomial (Fin (N + 1)) ℂ).coeff f = 0 := by
          by_contra hc
          have hd : ∑ i, f i = d := by
            rw [← OpenMathHelpers.weight_one_eq_sum f]
            apply p.property.2
            simpa only [MvPolynomial.mem_support_iff] using hc
          exact hfd hd
        have hwc (lam : I) : (w lam).coeff f = 0 := by
          by_contra hc
          have hd : ∑ i, f i = d := by
            rw [← OpenMathHelpers.weight_one_eq_sum f]
            apply OpenMathHelpers.msymm_homogeneous lam.1
            simpa only [MvPolynomial.mem_support_iff] using hc
          exact hfd hd
        simp [hpc, hwc]
    have hpS : p = ∑ lam : I, a lam • v lam := by
      apply Subtype.ext
      simpa [v, w] using hpeq
    rw [hpS]
    apply Submodule.sum_mem
    intro lam hlam
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨lam, rfl⟩
  refine ⟨Module.Basis.mk hli hsp.ge, ?_⟩
  intro lam
  change ((Module.Basis.mk hli hsp.ge : Module.Basis I ℂ S) lam :
    MvPolynomial (Fin (N + 1)) ℂ) = _
  rw [Module.Basis.mk_apply]

end PathLaws.Macdonald
