module

public import PathLaws.Macdonald.EigenbasisPart2

public import PathLaws.Macdonald.Defs.Polynomials
import PathLaws.Macdonald.EigenbasisAux
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial

/-! Finite-rank Macdonald eigenpolynomials from the shifts in Borodin–Corwin `difopSEC`.
The construction combines monicity in `MacSymFnSec` with the joint eigenrelation in `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section
/-- The normalized joint eigenvalues from Borodin–Corwin `prop5` distinguish
padded partitions. At positive `t` the elementary symmetric functions recover
the ordered spectral coordinates. At `t = 0` consecutive suffix sums recover
the parts. -/
theorem macdonaldDifference_eigenvalues_injective (N : ℕ) (q : QParameter) (t : TParameter) :
    Function.Injective (fun lam : QPartition N => fun r : Fin (N + 1) =>
      macdonaldDifferenceEigenvalue N q t (r.val + 1) lam) := by
  classical
  intro lam mu h
  have he (r : ℕ) (hr : r + 1 ≤ N + 1) :
      macdonaldDifferenceEigenvalue N q t (r + 1) lam =
        macdonaldDifferenceEigenvalue N q t (r + 1) mu :=
    congrFun h ⟨r, hr⟩
  have hq := (pow_right_strictAnti₀ q.2.1 q.2.2).injective
  by_cases ht : t.1 = 0
  · -- At zero only the suffix of each size survives. Consecutive sums recover each part.
    have hzero : t = zeroT := Subtype.ext ht
    subst t
    have hs (r : ℕ) (hr : r ≤ N + 1) :
        (∑ k ∈ Finset.range r, lam.1 ⟨N - k, by omega⟩) =
          ∑ k ∈ Finset.range r, mu.1 ⟨N - k, by omega⟩ := by
      cases r with
      | zero => simp
      | succ r =>
        have hv := he r hr
        rw [eigenvalue_zeroT N q _ hr lam, eigenvalue_zeroT N q _ hr mu] at hv
        exact hq (Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hv))
    apply Subtype.ext
    funext i
    have hi := i.isLt
    have hsucc := hs (N - i.val + 1) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hs (N - i.val) (by omega)] at hsucc
    have hindex : (⟨N - (N - i.val), by omega⟩ : Fin (N + 1)) = i := Fin.ext (by
      change N - (N - i.val) = i.val
      omega)
    rw [hindex] at hsucc
    exact Nat.add_left_cancel hsucc
  · -- At positive t restore the elementary symmetric functions of `prop5`.
    have hpos := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    let values (nu : QPartition N) := Finset.univ.val.map
      (fun i => (spectralCoordinate q t nu i : ℂ))
    have hSymm (r : ℕ) (hr : r ≤ N + 1) : (values lam).esymm r = (values mu).esymm r := by
      cases r with
      | zero => simp
      | succ r =>
        rw [← scaled_eigenvalue q t _ hr lam, ← scaled_eigenvalue q t _ hr mu, he r hr]
    -- Vieta's formula recovers the multiset of spectral coordinates.
    have hcard (nu : QPartition N) : (values nu).card = N + 1 := by simp [values]
    have hprod : ((values lam).map (fun z => Polynomial.X - Polynomial.C z)).prod =
        ((values mu).map (fun z => Polynomial.X - Polynomial.C z)).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard, hcard]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hSymm r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
    have hvalues : values lam = values mu := by
      simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hprod
    -- Both ordered lists are strictly increasing, so the multiset determines them pointwise.
    have hmem (nu : QPartition N) (x : ℝ) :
        (x : ℂ) ∈ values nu ↔ x ∈ Set.range (spectralCoordinate q t nu) := by
      simp only [values, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        Set.mem_range, Complex.ofReal_inj]
    have hrange : Set.range (spectralCoordinate q t lam) =
        Set.range (spectralCoordinate q t mu) := by
      ext x
      rw [← hmem lam, ← hmem mu, hvalues]
    have hcoords := (spectralCoordinate_strictMono q t hpos lam).eq_of_range_eq
      (spectralCoordinate_strictMono q t hpos mu) hrange
    apply Subtype.ext
    funext i
    apply hq
    exact mul_right_cancel₀ (pow_ne_zero _ hpos.ne') (congrFun hcoords i)
section TriangularAction

open Finset MvPolynomial DifferenceTriangular
open scoped Classical

variable {N : ℕ}
local notation "Poly" => MvPolynomial (Fin (N + 1)) ℂ
local notation "m" => fun nu : QPartition N =>
  msymm (Fin (N + 1)) ℂ (toNatPartition nu)
private def lowerPartitions (lam : QPartition N) : Finset (QPartition N) :=
  (partitionsOfSize N (partitionSize lam)).filter (StrictDominance · lam)
private lemma mem_lowerPartitions {mu lam : QPartition N} :
    mu ∈ lowerPartitions lam ↔ StrictDominance mu lam := by
  simp only [lowerPartitions, mem_filter, mem_partitionsOfSize]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
private def dominanceRank (lam : QPartition N) : ℕ :=
  ∑ k : Fin (N + 1), ∑ i ∈ univ.filter (· ≤ k), lam.1 i
private lemma dominanceRank_lt {mu lam : QPartition N} (h : StrictDominance mu lam) :
    dominanceRank mu < dominanceRank lam := by
  unfold dominanceRank
  apply sum_lt_sum (fun k _ => h.2.2 k)
  by_contra! he
  have hp (k : Fin (N + 1)) :
      (∑ i ∈ univ.filter (· ≤ k), mu.1 i) = ∑ i ∈ univ.filter (· ≤ k), lam.1 i :=
    le_antisymm (h.2.2 k) (he k (mem_univ k))
  apply h.2.1
  apply Subtype.ext
  funext i
  have hsplit (nu : QPartition N) :
      (∑ j ∈ univ.filter (· ≤ i), nu.1 j) =
        nu.1 i + ∑ j ∈ univ.filter (· < i), nu.1 j := by
    have hset : univ.filter (fun j => j ≤ i) = insert i (univ.filter (· < i)) := by
      ext j
      simp [le_iff_lt_or_eq, or_comm]
    rw [hset, sum_insert (by simp)]
  have hbelow : (∑ j ∈ univ.filter (· < i), mu.1 j) =
      ∑ j ∈ univ.filter (· < i), lam.1 j := by
    by_cases hi : i.val = 0
    · have hset : univ.filter (· < i) = ∅ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        change ¬j.val < i.val
        omega
      simp [hset]
    · let k : Fin (N + 1) := ⟨i.val - 1, by omega⟩
      have hset : univ.filter (· < i) = univ.filter (· ≤ k) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        change j.val < i.val ↔ j.val ≤ i.val - 1
        omega
      rw [hset, hp]
  have hi := hp i
  rw [hsplit, hsplit, hbelow] at hi
  exact Nat.add_right_cancel hi

private noncomputable def numeratorLinear (q : QParameter) (t : TParameter) (r : ℕ) :
    Poly →ₗ[ℂ] Poly :=
  ∑ I ∈ (univ : Finset (Fin (N + 1))).powersetCard r,
    ((LinearMap.mulLeft ℂ (∏ i, ∏ j ∈ univ.erase i, factor (t.1 : ℂ) I i j)) : Poly →ₗ[ℂ] Poly)
      ∘ₗ (shift (q.1 : ℂ) I).toLinearMap
private lemma numeratorLinear_apply (q : QParameter) (t : TParameter) (r : ℕ) (p : Poly) :
    numeratorLinear q t r p = macdonaldDifferenceNumerator N q t r p := by
  rw [numerator_eq]
  simp [numeratorLinear]
private abbrev denominatorMul (N : ℕ) :
    MvPolynomial (Fin (N + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (N + 1)) ℂ :=
  LinearMap.mulLeft ℂ (macdonaldDifferenceDenominator N)
private def differenceLinear (q : QParameter) (t : TParameter) (r : ℕ) : Poly →ₗ[ℂ] Poly :=
  (denominatorMul N).leftInverse ∘ₗ numeratorLinear q t r
private lemma difference_of_quotient (q : QParameter) (t : TParameter) (r : ℕ) {f g : Poly}
    (h : macdonaldDifferenceNumerator N q t r f = macdonaldDifferenceDenominator N * g) :
    differenceLinear q t r f = g := by
  rw [differenceLinear, LinearMap.comp_apply, numeratorLinear_apply, h]
  exact (denominatorMul N).leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (fun _ _ => mul_left_cancel₀ (macdonaldDifferenceDenominator_ne_zero N))) g
private lemma difference_quotient (q : QParameter) (t : TParameter) (r : ℕ)
    {f : Poly} (hf : f.IsSymmetric) :
    (differenceLinear q t r f).IsSymmetric ∧
      macdonaldDifferenceNumerator N q t r f =
        macdonaldDifferenceDenominator N * differenceLinear q t r f := by
  obtain ⟨g, hg, he⟩ := exists_symmetric_quotient q t r hf
  rw [difference_of_quotient q t r he]
  exact ⟨hg, he⟩
private abbrev belowSpan (lam : QPartition N) : Submodule ℂ Poly :=
  Submodule.span ℂ (m '' (lowerPartitions lam : Set (QPartition N)))
private lemma monomial_mem_belowSpan {mu lam : QPartition N}
    (h : mu ∈ lowerPartitions lam) : m mu ∈ belowSpan lam :=
  Submodule.subset_span ⟨mu, h, rfl⟩
private lemma lowerPartitions_subset {mu lam : QPartition N} (h : mu ∈ lowerPartitions lam) :
    lowerPartitions mu ⊆ lowerPartitions lam := by
  have hml := mem_lowerPartitions.mp h
  intro nu hnu
  have hnm := mem_lowerPartitions.mp hnu
  have hne : nu ≠ lam := by
    intro h'
    exact (Nat.ne_of_lt ((dominanceRank_lt hnm).trans (dominanceRank_lt hml))) (congrArg dominanceRank h')
  exact mem_lowerPartitions.mpr ⟨hnm.1.trans hml.1, hne, fun k => (hnm.2.2 k).trans (hml.2.2 k)⟩
private lemma belowSpan_le {mu lam : QPartition N} (h : mu ∈ lowerPartitions lam) :
    belowSpan mu ≤ belowSpan lam :=
  Submodule.span_mono (Set.image_mono (lowerPartitions_subset h))
private lemma belowSpan_symmetric (lam : QPartition N) :
    belowSpan lam ≤ (symmetricSubalgebra (Fin (N + 1)) ℂ).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro p ⟨mu, _, rfl⟩
  exact msymm_isSymmetric _ _ _
private lemma difference_triangular (q : QParameter) (t : TParameter) (r : ℕ) (hr : r ≤ N + 1)
    (mu : QPartition N) :
    differenceLinear q t r (m mu) - macdonaldDifferenceEigenvalue N q t r mu • m mu ∈
      belowSpan mu := by
  obtain ⟨a, ha⟩ := macdonaldDifference_monomial_triangular N q t r hr mu
  rw [difference_of_quotient q t r ha, add_sub_cancel_left]
  exact (belowSpan mu).sum_mem fun nu hn =>
    (belowSpan mu).smul_mem _ (monomial_mem_belowSpan hn)
private lemma shifted_surjective (A : Poly →ₗ[ℂ] Poly) (e : QPartition N → ℂ)
    (hA : ∀ mu, A (m mu) - e mu • m mu ∈ belowSpan mu) (lam : QPartition N)
    (hsep : ∀ mu ∈ lowerPartitions lam, e mu ≠ e lam) :
    ∃ B : belowSpan lam →ₗ[ℂ] belowSpan lam, Function.Bijective B ∧
      ∀ x : belowSpan lam, (B x : Poly) = A x - e lam • (x : Poly) := by
  let W := belowSpan lam
  let T := A - e lam • LinearMap.id
  have hmono (mu : QPartition N) (hm : mu ∈ lowerPartitions lam) :
      T (m mu) ∈ W := by
    have hdiff := belowSpan_le hm (hA mu)
    have hs := W.smul_mem (e mu - e lam) (monomial_mem_belowSpan hm)
    convert W.add_mem hdiff hs using 1
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
    abel
  have hpres (p : Poly) (hp : p ∈ W) : T p ∈ W := by
    have hle : W ≤ W.comap T := by
      apply Submodule.span_le.mpr
      rintro p ⟨mu, hm, rfl⟩
      exact hmono mu hm
    exact hle hp
  let B := T.restrict hpres
  refine ⟨B, ?_, fun _ => rfl⟩
  let _ : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ (Set.Finite.image _ (lowerPartitions lam).finite_toSet)
  -- The nonzero shifted diagonals put each lower monomial in the range, in dominance order.
  have hgen (mu : QPartition N) (hm : mu ∈ lowerPartitions lam) :
      (⟨m mu, monomial_mem_belowSpan hm⟩ : W) ∈ LinearMap.range B := by
    induction mu using (measure dominanceRank).wf.induction with
    | h mu ih =>
      let u : W := ⟨m mu, monomial_mem_belowSpan hm⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).mp (hA mu)
      have hz : (⟨A (m mu) - e mu • m mu, belowSpan_le hm (hA mu)⟩ : W) ∈ LinearMap.range B := by
        let v (nu : lowerPartitions mu) : W :=
          ⟨m nu, belowSpan_le hm (monomial_mem_belowSpan nu.2)⟩
        have hv (nu : lowerPartitions mu) : v nu ∈ LinearMap.range B :=
          ih nu (dominanceRank_lt (mem_lowerPartitions.mp nu.2)) (lowerPartitions_subset hm nu.2)
        have heq : (⟨A (m mu) - e mu • m mu, belowSpan_le hm (hA mu)⟩ : W) =
            ∑ nu : lowerPartitions mu, a nu • v nu := by
          apply Subtype.ext
          simpa [v, Finset.sum_finset_coe] using ha.symm
        rw [heq]
        exact (LinearMap.range B).sum_mem fun nu _ => (LinearMap.range B).smul_mem _ (hv nu)
      have hu : (e mu - e lam) • u ∈ LinearMap.range B := by
        have heq : (e mu - e lam) • u =
            B u - ⟨A (m mu) - e mu • m mu, belowSpan_le hm (hA mu)⟩ := by
          apply Subtype.ext
          change (e mu - e lam) • m mu = (A (m mu) - e lam • m mu) - (A (m mu) - e mu • m mu)
          rw [sub_smul]
          abel
        rw [heq]
        exact (LinearMap.range B).sub_mem (LinearMap.mem_range_self B u) hz
      simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (hsep mu hm))] using
        (LinearMap.range B).smul_mem (e mu - e lam)⁻¹ hu
  have hrange : LinearMap.range B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℂ).mp x.property
    have heq : x = ∑ mu : lowerPartitions lam, a mu •
        (⟨m mu, monomial_mem_belowSpan mu.2⟩ : W) := by
      apply Subtype.ext
      simpa [Finset.sum_finset_coe] using ha.symm
    rw [heq]
    exact (LinearMap.range B).sum_mem fun mu _ => (LinearMap.range B).smul_mem _ (hgen mu mu.2)
  have hs := LinearMap.range_eq_top.mp hrange
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
private lemma construct_eigenpolynomial (q : QParameter) (t : TParameter)
    (lam : QPartition N) (A : Poly →ₗ[ℂ] Poly) (e : QPartition N → ℂ)
    (hA : ∀ mu, A (m mu) - e mu • m mu ∈ belowSpan mu)
    (hsep : ∀ mu ∈ lowerPartitions lam, e mu ≠ e lam)
    (hcomm : ∀ r : Fin (N + 1), ∀ f : Poly, IsMacdonaldMonic lam f → f.IsSymmetric →
      A (differenceLinear q t (r.val + 1) f) = differenceLinear q t (r.val + 1) (A f))
    (hAeq : ∀ f : Poly, IsMacdonaldEigenpolynomial q t lam f → A f = e lam • f) :
    ∃! f : Poly, IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f := by
  obtain ⟨B, hB, hBA⟩ := shifted_surjective A e hA lam hsep
  -- Correct the leading monomial by solving the shifted equation in the lower span.
  let v : belowSpan lam := ⟨A (m lam) - e lam • m lam, hA lam⟩
  obtain ⟨w, hw⟩ := hB.2 v
  let f : Poly := m lam - w
  have hf : A f = e lam • f := by
    have he := congrArg Subtype.val hw
    rw [hBA] at he
    change A (w : Poly) - e lam • (w : Poly) = A (m lam) - e lam • m lam at he
    simpa only [f, map_sub, smul_sub] using (sub_eq_sub_iff_sub_eq_sub.mp he.symm)
  have hfs : f.IsSymmetric := by
    change m lam - (w : Poly) ∈ (symmetricSubalgebra (Fin (N + 1)) ℂ).toSubmodule
    exact (symmetricSubalgebra (Fin (N + 1)) ℂ).toSubmodule.sub_mem
      (msymm_isSymmetric _ _ _) (belowSpan_symmetric lam w.property)
  have htri (r : Fin (N + 1)) : differenceLinear q t (r.val + 1) f -
      macdonaldDifferenceEigenvalue N q t (r.val + 1) lam • f ∈ belowSpan lam := by
    let C : Poly →ₗ[ℂ] Poly := differenceLinear q t (r.val + 1)
    let c := macdonaldDifferenceEigenvalue N q t (r.val + 1) lam
    have hC : belowSpan lam ≤ (belowSpan lam).comap C := by
      apply Submodule.span_le.mpr
      rintro p ⟨mu, hm, rfl⟩
      have hd := belowSpan_le hm (difference_triangular q t (r.val + 1) r.isLt mu)
      have hs := (belowSpan lam).smul_mem (macdonaldDifferenceEigenvalue N q t (r.val + 1) mu)
        (monomial_mem_belowSpan hm)
      change C (m mu) ∈ belowSpan lam
      simpa only [sub_add_cancel] using (belowSpan lam).add_mem hd hs
    change C f - c • f ∈ _
    rw [show C f - c • f = (C (m lam) - c • m lam) - (C w - c • (w : Poly)) by
      simp only [f, map_sub, smul_sub]; abel]
    exact (belowSpan lam).sub_mem (difference_triangular q t (r.val + 1) r.isLt lam)
      ((belowSpan lam).sub_mem (hC w.property) ((belowSpan lam).smul_mem _ w.property))
  have hfm : IsMacdonaldMonic lam f := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp w.property
    refine ⟨fun mu => -a mu, ?_⟩
    change m lam - (w : Poly) = m lam + ∑ mu ∈ lowerPartitions lam, -a mu • m mu
    rw [← ha, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [neg_smul]
  refine ⟨f, ⟨hfm, ?_⟩, ?_⟩
  · intro r
    let C : Poly →ₗ[ℂ] Poly := differenceLinear q t (r.val + 1)
    let c := macdonaldDifferenceEigenvalue N q t (r.val + 1) lam
    have hcom : A (C f) = C (A f) := hcomm r f hfm hfs
    let z : belowSpan lam := ⟨C f - c • f, htri r⟩
    have hz : B z = 0 := by
      apply Subtype.ext
      rw [hBA]
      change A (C f - c • f) - e lam • (C f - c • f) = 0
      simp only [map_sub, map_smul, hcom, hf, smul_sub, smul_comm c (e lam), sub_self]
    have hz' : z = 0 := hB.1 (hz.trans (map_zero B).symm)
    have he : C f = c • f := sub_eq_zero.mp (congrArg Subtype.val hz')
    exact (difference_quotient q t (r.val + 1) hfs).2.trans (congrArg (_ * ·) he)
  · intro g ⟨hg, hge⟩
    obtain ⟨a, ha⟩ := hg
    have hdiff : g - f ∈ belowSpan lam := by
      have hsub : g - f = (∑ mu ∈ lowerPartitions lam, a mu • m mu) + w := by
        change g - (m lam - w) = _
        rw [show g = m lam + ∑ mu ∈ lowerPartitions lam, a mu • m mu from ha]
        abel
      rw [hsub]
      exact (belowSpan lam).add_mem ((belowSpan lam).sum_mem fun mu hmu =>
        (belowSpan lam).smul_mem _ (monomial_mem_belowSpan hmu)) w.property
    let z : belowSpan lam := ⟨g - f, hdiff⟩
    have hz : B z = 0 := by
      apply Subtype.ext
      rw [hBA]
      change A (g - f) - e lam • (g - f) = 0
      simp only [map_sub, hAeq _ hge, hf, smul_sub, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val (hB.1 (hz.trans (map_zero B).symm)))
private lemma first_eigenpolynomial (q : QParameter) (t : TParameter)
    (lam : QPartition N)
    (hsep : ∀ mu ∈ lowerPartitions lam,
      macdonaldDifferenceEigenvalue N q t 1 mu ≠ macdonaldDifferenceEigenvalue N q t 1 lam) :
    ∃! f : Poly, IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f := by
  refine construct_eigenpolynomial q t lam (differenceLinear q t 1) _
    (difference_triangular q t 1 (by omega)) hsep ?_ ?_
  · intro r f _ hfs
    exact EigenbasisAux.cleared_difference_commute_one q t (r.val + 1)
      (difference_quotient q t 1 hfs).2 (difference_quotient q t (r.val + 1) hfs).2
      (difference_quotient q t 1 (difference_quotient q t (r.val + 1) hfs).1).2
      (difference_quotient q t (r.val + 1) (difference_quotient q t 1 hfs).1).2
  · intro f hf
    exact difference_of_quotient q t 1 (hf 0)
private def diagonalPolynomial (a : Fin (N + 1) → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.monomial (N - i.val) (a i)
private lemma diagonalPolynomial_injective :
    Function.Injective (diagonalPolynomial (N := N)) := by
  intro a b h
  funext i
  have hi (j : Fin (N + 1)) : N - j.val = N - i.val ↔ j = i := by
    have h₁ := j.isLt
    have h₂ := i.isLt
    constructor
    · intro hh
      exact Fin.ext (by omega)
    · rintro rfl
      rfl
  simpa only [diagonalPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi,
    sum_ite_eq', mem_univ, ite_true] using congrArg (fun p : Polynomial ℂ => p.coeff (N - i.val)) h
private lemma polynomial_separator (U : Finset (QPartition N))
    (p : QPartition N → Polynomial ℂ) (hp : Function.Injective p) :
    ∃ R : Polynomial ℂ, R ≠ 0 ∧ ∀ z, R.eval z ≠ 0 → Set.InjOn (fun mu => (p mu).eval z) U := by
  refine ⟨∏ mu ∈ U, ∏ nu ∈ U.erase mu, (p mu - p nu), ?_, ?_⟩
  · exact prod_ne_zero_iff.mpr fun mu _ => prod_ne_zero_iff.mpr fun nu hn =>
      sub_ne_zero.mpr (hp.ne (ne_of_mem_erase hn).symm)
  · intro z hz mu hm nu hn he
    by_contra hne
    apply hz
    simp only [Polynomial.eval_prod, Polynomial.eval_sub]
    exact prod_eq_zero hm (prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, hn⟩) (sub_eq_zero.mpr he))
private lemma first_diagonal_eval (q : QParameter) (t : TParameter) (mu : QPartition N) :
    (diagonalPolynomial fun i => (q.1 : ℂ) ^ mu.1 i).eval (t.1 : ℂ) =
      macdonaldDifferenceEigenvalue N q t 1 mu := by
  simp [diagonalPolynomial, macdonaldDifferenceEigenvalue, powersetCard_one, Finset.sum_map,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
private lemma commute_monomial (q : QParameter) (t : TParameter) (r s : Fin (N + 1))
    (lam : QPartition N) :
    differenceLinear q t (r.val + 1) (differenceLinear q t (s.val + 1) (m lam)) =
      differenceLinear q t (s.val + 1) (differenceLinear q t (r.val + 1) (m lam)) := by
  let U := partitionsOfSize N (partitionSize lam)
  let p (mu : QPartition N) := diagonalPolynomial fun i => (q.1 : ℂ) ^ mu.1 i
  have hp : Function.Injective p := by
    intro mu nu he
    apply Subtype.ext
    funext i
    apply (pow_right_strictAnti₀ q.2.1 q.2.2).injective
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow] using congrFun (diagonalPolynomial_injective he) i
  obtain ⟨R, hR, hsep⟩ := polynomial_separator U p hp
  let D (v : TParameter) (i : Fin (N + 1)) : Poly →ₗ[ℂ] Poly := differenceLinear q v (i.val + 1)
  -- Away from the collision polynomial, the monic joint eigenvectors span by triangularity.
  have hgen (v : TParameter) (hv : R.eval (v.1 : ℂ) ≠ 0) (mu : QPartition N) (hm : mu ∈ U) :
      (D v r ∘ₗ D v s - D v s ∘ₗ D v r) (m mu) = 0 := by
    induction mu using (measure dominanceRank).wf.induction with
    | h mu ih =>
      have hdeg (nu : QPartition N) (hn : nu ∈ lowerPartitions mu) : nu ∈ U :=
        mem_partitionsOfSize.mpr ((mem_lowerPartitions.mp hn).1.trans (mem_partitionsOfSize.mp hm))
      obtain ⟨f, ⟨⟨a, ha⟩, hf⟩, _⟩ := first_eigenpolynomial q v mu (fun nu hn he =>
        (mem_lowerPartitions.mp hn).2.1 (hsep _ hv (hdeg nu hn) hm (by
          simpa only [p, first_diagonal_eval] using he)))
      have he (i : Fin (N + 1)) : D v i f = macdonaldDifferenceEigenvalue N q v (i.val + 1) mu • f :=
        difference_of_quotient q v _ (hf i)
      let L := D v r ∘ₗ D v s - D v s ∘ₗ D v r
      have hz : L f = 0 := by
        simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, he, map_smul, smul_smul]
        rw [mul_comm, sub_self]
      have ha' : f = m mu + ∑ nu ∈ lowerPartitions mu, a nu • m nu := ha
      rw [ha', map_add, map_sum, sum_eq_zero (fun nu hn => by
        rw [map_smul, ih nu (dominanceRank_lt (mem_lowerPartitions.mp hn)) (hdeg nu hn), smul_zero]),
        add_zero] at hz
      exact hz
  let K := FractionRing Poly
  obtain ⟨H, hH⟩ := EigenbasisAux.difference_comp_polynomial q (r.val + 1) (s.val + 1) (m lam)
  obtain ⟨J, hJ⟩ := EigenbasisAux.difference_comp_polynomial q (s.val + 1) (r.val + 1) (m lam)
  have hh (v : TParameter) (i j : Fin (N + 1)) :
      macdonaldDifferenceNumerator N q v (j.val + 1) (m lam) =
        macdonaldDifferenceDenominator N * D v j (m lam) ∧
      macdonaldDifferenceNumerator N q v (i.val + 1) (D v j (m lam)) =
        macdonaldDifferenceDenominator N * D v i (D v j (m lam)) := by
    have hs : (m lam).IsSymmetric := msymm_isSymmetric _ _ _
    exact ⟨(difference_quotient q v (j.val + 1) hs).2,
      (difference_quotient q v (i.val + 1) (difference_quotient q v (j.val + 1) hs).1).2⟩
  have hinj : Function.Injective (algebraMap ℂ K) := (algebraMap ℂ K).injective
  -- Multiplying by the collision polynomial makes the commutator vanish at every parameter.
  have hpoly : R.map (algebraMap ℂ K) * (H - J) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let z : TParameter → K := fun v => algebraMap ℂ K (v.1 : ℂ)
    let _ : Infinite TParameter := Set.Ico.infinite zero_lt_one
    have hz : Function.Injective z := hinj.comp (Complex.ofReal_injective.comp Subtype.val_injective)
    apply ((Set.infinite_univ : (Set.univ : Set TParameter).Infinite).image hz.injOn).mono
    rintro _ ⟨v, _, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, z,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, K]
    by_cases hv : R.eval (v.1 : ℂ) = 0
    · rw [hv, map_zero, zero_mul]
    · have hc := sub_eq_zero.mp (hgen v hv lam (mem_partitionsOfSize.mpr rfl))
      change D v r (D v s (m lam)) = D v s (D v r (m lam)) at hc
      rw [hH v (hh v r s).1 (hh v r s).2, hJ v (hh v s r).1 (hh v s r).2, hc, sub_self, mul_zero]
  have hHJ := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left
    (fun hz => hR ((Polynomial.map_injective _ hinj) (hz.trans (Polynomial.map_zero _).symm))))
  apply IsFractionRing.injective Poly K
  rw [← hH t (hh t r s).1 (hh t r s).2, ← hJ t (hh t s r).1 (hh t s r).2, hHJ]

/-- The unique monic triangular joint eigenpolynomial. Borodin–Corwin
`MacSymFnSec` cites Macdonald VI (4.7) for triangularity with power-sum
orthogonality, and `prop5` cites VI (4.15) for the joint eigenrelation.
The approved finite-rank derivation uses the shift formula in `difopSEC`,
its triangular action, and commutation. -/
theorem existsUnique_macdonaldEigenpolynomial (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    ∃! P : MvPolynomial (Fin (N + 1)) ℂ, IsMacdonaldMonic lam P ∧
      IsMacdonaldEigenpolynomial q t lam P := by
  let D (i : Fin (N + 1)) : Module.End ℂ (MvPolynomial (Fin (N + 1)) ℂ) :=
    differenceLinear q t (i.val + 1)
  let e (i : Fin (N + 1)) := macdonaldDifferenceEigenvalue N q t (i.val + 1)
  let p (mu : QPartition N) := diagonalPolynomial (fun i => e i mu)
  have hp : Function.Injective p := fun _ _ h =>
    macdonaldDifference_eigenvalues_injective N q t (diagonalPolynomial_injective h)
  -- Evaluate the joint eigenvalue polynomials at a point separating the finite set of partitions.
  obtain ⟨R, hR, hsep⟩ := polynomial_separator (insert lam (lowerPartitions lam)) p hp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, R.eval z ≠ 0 := by
    by_contra! h
    exact hR (R.eq_zero_of_infinite_isRoot (by simpa [Polynomial.IsRoot, h] using
      (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)))
  let w (i : Fin (N + 1)) := z ^ (N - i.val)
  let A := ∑ i, w i • D i
  let E (mu : QPartition N) := ∑ i, w i * e i mu
  have hEval (mu : QPartition N) : (p mu).eval z = E mu := by
    simp [p, E, diagonalPolynomial, w, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
  refine construct_eigenpolynomial q t lam A E ?_ (fun mu hm he => ?_) ?_ ?_
  · intro mu
    simp only [A, E, LinearMap.sum_apply, LinearMap.smul_apply, sum_smul, mul_smul, ← sum_sub_distrib,
      ← smul_sub]
    exact (belowSpan mu).sum_mem fun i _ => (belowSpan mu).smul_mem _
      (difference_triangular q t (i.val + 1) i.isLt mu)
  · exact (mem_lowerPartitions.mp hm).2.1 (hsep z hz (mem_insert_of_mem hm) (mem_insert_self _ _)
      (by simpa only [hEval] using he))
  · intro r f ⟨a, ha⟩ _
    have hc (i : Fin (N + 1)) : D i (D r f) = D r (D i f) := by
      simp only [ha, map_add, map_sum, map_smul, D, commute_monomial q t i r]
    change A (D r f) = D r (A f)
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hc]
  · intro f hf
    have he (i : Fin (N + 1)) : D i f = e i lam • f :=
      difference_of_quotient q t _ (hf i)
    simp only [A, E, LinearMap.sum_apply, LinearMap.smul_apply, sum_smul, he, mul_smul]

end TriangularAction
end
end PathLaws.Macdonald
