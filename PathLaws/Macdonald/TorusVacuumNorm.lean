module

public import PathLaws.Macdonald.TorusVacuumNormAux
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-! The vacuum normalization of Borodin–Corwin `9ex1d`, by the approved
finite q-Dyson and analytic continuation derivation. -/

@[expose] public section

open Finset Filter MeasureTheory KPZErgodicity.GridTail Polynomial
open scoped BigOperators Topology

namespace PathLaws.Macdonald

noncomputable section

local notation "Θ" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "torusHaar" => Measure.pi (fun _ => AddCircle.haarAddCircle (T := 2 * Real.pi))
private def qInteger (t : ℂ) (n : ℕ) := ∑ r ∈ range n, t ^ r
private def qFactorial (t : ℂ) (n : ℕ) := ∏ r ∈ range n, qInteger t (r + 1)
private lemma qInteger_mul (t : ℂ) (n : ℕ) : (1 - t) * qInteger t n = 1 - t ^ n := by
  induction n with
  | zero => simp [qInteger]
  | succ n ih =>
    simp only [qInteger, sum_range_succ, mul_add] at ih ⊢
    rw [ih, pow_succ]
    ring
private lemma sum_vandermonde_ratio (n : ℕ) (t : ℂ) (ht : t ≠ 1)
    (z : Fin (n + 1) → ℂ) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) :
    (∑ i, ∏ j ∈ univ.erase i, (t * z i - z j) / (z i - z j)) = qInteger t (n + 1) := by
  let A : Polynomial ℂ := ∏ i, (C t * X - C (z i))
  let B : Polynomial ℂ := ∏ i, (X - C (z i))
  let F := (A - B).divX
  have hline (a b : ℂ) : (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by
      simp [(Polynomial.natDegree_C_mul_le a Polynomial.X).trans (show (Polynomial.X : Polynomial ℂ).natDegree ≤ 1 by simp)])
  have hdeg : F.degree < (univ : Finset (Fin (n + 1))).card := by
    have hA : A.natDegree ≤ n + 1 :=
      (Polynomial.natDegree_prod_le _ _).trans (by simpa using sum_le_sum fun i (_ : i ∈ univ) => hline t (z i))
    have hB : B.natDegree ≤ n + 1 := Polynomial.natDegree_prod_le _ _ |>.trans (by simp)
    have hAB := (Polynomial.natDegree_sub_le A B).trans (max_le hA hB)
    rw [card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (show F.natDegree < n + 1 by
      dsimp only [F]
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega)
  have hcoeff : F.coeff n = t ^ (n + 1) - 1 := by
    simp only [F, Polynomial.coeff_divX, Polynomial.coeff_sub]
    congr 1
    · simpa [A, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] using
        (Polynomial.coeff_prod_of_natDegree_le (s := univ)
          (fun i => Polynomial.C t * Polynomial.X - Polynomial.C (z i)) 1 (fun i _ => hline t (z i)))
    · have h := Polynomial.coeff_prod_of_natDegree_le (univ : Finset (Fin (n + 1)))
        (fun i => X - C (z i)) 1 (fun i _ => by simp)
      simp only [card_univ, Fintype.card_fin, Nat.mul_one] at h
      dsimp only [B]
      rw [h]
      exact prod_eq_one fun i _ => by simp [Polynomial.coeff_sub]
  have heval (i : Fin (n + 1)) :
      F.eval (z i) = (t - 1) * ∏ j ∈ univ.erase i, (t * z i - z j) := by
    have h0 : (A - B).coeff 0 = 0 := by simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, A, B]
    have h := congrArg (Polynomial.eval (z i)) (Polynomial.divX_mul_X_add (A - B))
    simp only [h0, map_zero, Polynomial.eval_mul,
      Polynomial.eval_X, add_zero, Polynomial.eval_sub] at h
    have hB : B.eval (z i) = 0 := by
      simp only [B, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    have hA : A.eval (z i) =
        (t * z i - z i) * ∏ j ∈ univ.erase i, (t * z i - z j) := by
      simp only [A, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      exact (mul_prod_erase _ _ (mem_univ i)).symm
    rw [hA, hB, sub_zero] at h
    apply (mul_right_cancel₀ (hz0 i))
    rw [h]
    ring
  -- Apply Lagrange interpolation to the polynomial after removing its zero at the origin.
  have h := Lagrange.coeff_eq_sum (s := univ) (v := z) hz.injOn hdeg
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel, hcoeff, heval,
    mul_div_assoc, ← prod_div_distrib, ← mul_sum] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [← h]
  have hg := qInteger_mul t (n + 1)
  linear_combination hg
private def vandermondeRatio {n : ℕ} (t : ℂ) (z : Fin n → ℂ) :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), (t * z i - z j) / (z i - z j)
private lemma sum_vandermonde_permutations (n : ℕ) (t : ℂ) (ht : t ≠ 1)
    (z : Fin (n + 1) → ℂ) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) :
    (∑ e : Equiv.Perm (Fin (n + 1)), vandermondeRatio t (z ∘ e)) = qFactorial t (n + 1) := by
  classical
  induction n with
  | zero => simp [vandermondeRatio, prod_filter, qFactorial, qInteger]
  | succ n ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    have hsplit (i : Fin (n + 2)) (e : Equiv.Perm (Fin (n + 1))) :
        vandermondeRatio t (z ∘ Equiv.Perm.decomposeFin'.symm (i, e)) =
          (∏ j ∈ univ.erase i, (t * z i - z j) / (z i - z j)) *
          vandermondeRatio t ((z ∘ i.succAbove) ∘ e) := by
      unfold vandermondeRatio
      rw [Fin.prod_univ_succ]
      simp only [Function.comp_apply, Equiv.Perm.decomposeFin'_symm,
        Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]
      congr 1
      · have h0 : (univ.filter (0 < ·) : Finset (Fin (n + 2))) = Ioi 0 := by ext j; simp [pos_iff_ne_zero]
        rw [h0, Fin.Ioi_zero_eq_map, prod_map]
        simp only [Fin.coe_succEmb, Equiv.Perm.decomposeFin'Symm_succ]
        rw [Equiv.prod_comp e (fun j => (t * z i - z (i.succAbove j)) /
          (z i - z (i.succAbove j)))]
        apply prod_bij (fun j : Fin (n + 1) => fun _ => i.succAbove j)
        · exact fun j _ => mem_erase.mpr ⟨Fin.succAbove_ne _ _, mem_univ _⟩
        · exact fun _ _ _ _ h => Fin.succAbove_right_injective h
        · intro j hj
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
          exact ⟨a, mem_univ _, rfl⟩
        · intros; rfl
      · apply prod_congr rfl
        intro j _
        simp only [prod_filter, Fin.prod_univ_succ]
        simp [Fin.succ_lt_succ_iff, not_lt_of_ge (Fin.zero_le j.succ),
          Equiv.Perm.decomposeFin'Symm_succ]
    simp_rw [hsplit, ← mul_sum]
    have hrest (i : Fin (n + 2)) := ih (z ∘ i.succAbove)
      (hz.comp (Fin.succAbove_right_injective (p := i))) (fun j => hz0 (i.succAbove j))
    simp_rw [hrest, ← sum_mul, sum_vandermonde_ratio _ t ht z hz hz0]
    conv_rhs => rw [qFactorial, prod_range_succ]
    exact mul_comm _ _

private def dysonWeight {n : ℕ} (q : QParameter) (k : ℕ) (z : Fin n → ℂ) :=
  ∏ i, ∏ j ∈ univ.filter (i < ·),
    qPochhammer q (z i / z j) k * qPochhammer q ((q.1 : ℂ) * (z j / z i)) k
private def torusWeight {n : ℕ} (q : QParameter) (t : ℂ) (z : Fin n → ℂ) :=
  ∏ i, ∏ j ∈ univ.erase i,
    qPochhammerInf q (z i / z j) / qPochhammerInf q (t * (z i / z j))
private lemma prod_offDiag {A : Type*} [CommMonoid A] {n : ℕ} (f : Fin n → Fin n → A) :
    (∏ i, ∏ j ∈ univ.erase i, f i j) =
      ∏ i, ∏ j ∈ univ.filter (i < ·), f i j * f j i := by
  classical
  have h (i : Fin n) : univ.erase i = univ.filter (i ≠ ·) := by ext j; simp [ne_comm]
  simp only [h, prod_filter]
  have hsplit (i j : Fin n) : (if i < j then f i j * f j i else 1) =
      (if i < j then f i j else 1) * (if i < j then f j i else 1) := by split_ifs <;> simp
  simp_rw [hsplit, prod_mul_distrib]
  rw [show (∏ i, ∏ j, if i < j then f j i else 1) =
      ∏ i, ∏ j, if j < i then f i j else 1 from prod_comm, ← prod_mul_distrib]
  simp_rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, hij.ne, not_lt_of_ge hij.le]
  · subst j
    simp
  · simp [hij, hij.ne', not_lt_of_ge hij.le]
private lemma torusWeight_perm {n : ℕ} (q : QParameter) (t : ℂ) (z : Fin n → ℂ)
    (e : Equiv.Perm (Fin n)) : torusWeight q t (z ∘ e) = torusWeight q t z := by
  unfold torusWeight
  simp only [Function.comp_apply]
  have h (i : Fin n) :
      (∏ j ∈ univ.erase i, qPochhammerInf q (z (e i) / z (e j)) /
            qPochhammerInf q (t * (z (e i) / z (e j)))) =
        ∏ j ∈ univ.erase (e i), qPochhammerInf q (z (e i) / z j) /
            qPochhammerInf q (t * (z (e i) / z j)) := by
    apply prod_bij (fun j _ => e j)
    · intro j hj
      exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (e.injective h), mem_univ _⟩
    · exact fun _ _ _ _ h => e.injective h
    · intro j hj
      refine ⟨e.symm j, mem_erase.mpr ⟨?_, mem_univ _⟩, e.apply_symm_apply j⟩
      exact fun he => (mem_erase.mp hj).1 (by rw [← he, e.apply_symm_apply])
    · intros
      rfl
  simp_rw [h]
  exact Equiv.prod_comp e (fun i => ∏ j ∈ univ.erase i, qPochhammerInf q (z i / z j) /
    qPochhammerInf q (t * (z i / z j)))
private lemma qPochhammer_shift (q : QParameter) (a : ℂ) (k : ℕ) :
    (1 - a) * qPochhammer q ((q.1 : ℂ) * a) k =
      qPochhammer q a k * (1 - (q.1 : ℂ) ^ k * a) := by
  simp only [qPochhammer]
  have hs := prod_range_succ' (fun r => 1 - a * (q.1 : ℂ) ^ r) k
  rw [prod_range_succ, pow_zero, mul_one] at hs
  simpa only [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hs.symm
private lemma torusWeight_finite {n : ℕ} (q : QParameter) (k : ℕ) (hk : 0 < k)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    torusWeight q ((q.1 : ℂ) ^ k) z =
      ∏ i, ∏ j ∈ univ.filter (i < ·),
        qPochhammer q (z i / z j) k * qPochhammer q (z j / z i) k := by
  unfold torusWeight
  have h (a : ℂ) (ha : ‖a‖ = 1) :
      qPochhammerInf q a / qPochhammerInf q ((q.1 : ℂ) ^ k * a) = qPochhammer q a k := by
    rw [div_eq_iff, mul_comm ((q.1 : ℂ) ^ k), qPochhammer_mul_tail_arg]
    apply qPochhammerInf_ne_zero
    simp only [norm_mul, norm_pow, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos q.2.1]
    exact pow_lt_one₀ q.2.1.le q.2.2 hk.ne'
  have hr (i j : Fin n) : ‖z i / z j‖ = 1 := by simp only [norm_div, hz, div_one]
  simp_rw [h _ (hr _ _)]
  exact prod_offDiag _
private lemma symmetrize_dyson (N k : ℕ) (hk : 0 < k) (q : QParameter)
    (z : Fin (N + 1) → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (∑ e : Equiv.Perm (Fin (N + 1)), dysonWeight q k (z ∘ e)) =
      qFactorial ((q.1 : ℂ) ^ k) (N + 1) * torusWeight q ((q.1 : ℂ) ^ k) z := by
  classical
  let t := (q.1 : ℂ) ^ k
  have hz0 (i) : z i ≠ 0 := by intro h; simpa [h] using hz i
  have ht : t ≠ 1 := by
    have h : ‖t‖ < 1 := by
      simpa [t, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1] using pow_lt_one₀ q.2.1.le q.2.2 hk.ne'
    exact fun he => by simp [he] at h
  by_cases hinj : Function.Injective z
  · have hterm (e : Equiv.Perm (Fin (N + 1))) :
        dysonWeight q k (z ∘ e) = torusWeight q t z * vandermondeRatio t ((fun i => (z i)⁻¹) ∘ e) := by
      rw [← torusWeight_perm q t z e, torusWeight_finite q k hk (z ∘ e) (fun i => hz (e i))]
      unfold dysonWeight vandermondeRatio
      simp only [← prod_mul_distrib, Function.comp_apply]
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j hij
      have hne : z (e i) ≠ z (e j) := fun h =>
        (mem_filter.mp hij).2.ne (e.injective (hinj h))
      rw [mul_assoc]
      congr 1
      have hf : 1 - z (e j) / z (e i) ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h
        have hh := (div_eq_iff (hz0 (e i))).mp h.symm
        exact hne (by simpa using hh.symm)
      apply mul_right_cancel₀ hf
      rw [mul_comm (qPochhammer q _ k) (1 - z (e j) / z (e i)), qPochhammer_shift]
      have hh : (z (e i))⁻¹ - (z (e j))⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
      dsimp only [t]
      field_simp [hz0 (e i), hz0 (e j), hh, sub_ne_zero.mpr hne]
      ring
    simp_rw [hterm, ← mul_sum]
    rw [sum_vandermonde_permutations N t ht (fun i => (z i)⁻¹)
      (inv_injective.comp hinj) (fun i => inv_ne_zero (hz0 i))]
    exact mul_comm _ _
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hinj
    have hz' : ∀ e : Equiv.Perm (Fin (N + 1)), dysonWeight q k (z ∘ e) = 0 := by
      intro e
      have he (a b : Fin (N + 1)) (h : a < b) (hab : z (e a) = z (e b)) :
          dysonWeight q k (z ∘ e) = 0 := by
        apply prod_eq_zero (mem_univ a)
        apply prod_eq_zero (mem_filter.mpr ⟨mem_univ b, h⟩)
        simp only [Function.comp_apply, hab, div_self (hz0 (e b)), qPochhammer]
        rw [prod_eq_zero (mem_range.mpr hk) (by simp), zero_mul]
      have hne' : e.symm i ≠ e.symm j := fun h => hne (e.symm.injective h)
      rcases lt_or_gt_of_ne hne' with h | h
      · exact he _ _ h (by simpa using heq)
      · exact he _ _ h (by simpa using heq.symm)
    simp only [hz', sum_const_zero]
    symm
    rw [torusWeight_finite q k hk z hz, mul_eq_zero]
    right
    have he (a b : Fin (N + 1)) (h : a < b) (hab : z a = z b) :
        (∏ i, ∏ j ∈ univ.filter (i < ·),
          qPochhammer q (z i / z j) k * qPochhammer q (z j / z i) k) = 0 := by
      apply prod_eq_zero (mem_univ a)
      apply prod_eq_zero (mem_filter.mpr ⟨mem_univ b, h⟩)
      simp only [hab, div_self (hz0 b), qPochhammer]
      rw [prod_eq_zero (mem_range.mpr hk) (by simp), zero_mul]
    rcases lt_or_gt_of_ne hne with h | h
    · exact he _ _ h heq
    · exact he _ _ h heq.symm

private def haarPoint {N : ℕ} (z : Fin (N + 1) → Θ) (i : Fin (N + 1)) := fourier 1 (z i)
private def disk := Metric.ball (0 : ℂ) 1
private def pochhammerProduct {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    (q : QParameter) (a : A) (w : ℂ) : A :=
  ∏' r : ℕ, (1 - (w * (q.1 : ℂ) ^ r) • a)
private lemma pochhammerProduct_multipliable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] [CompleteSpace A] (q : QParameter) (a : A) (w : ℂ) :
    Multipliable (fun r : ℕ => 1 - (w * (q.1 : ℂ) ^ r) • a) := by
  have hs := (summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left (‖w‖ * ‖a‖)
  refine (multipliable_one_add_of_summable (f := fun r => -((w * (q.1 : ℂ) ^ r) • a))
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_)).congr (fun r => by simp [sub_eq_add_neg])
  rw [norm_neg]
  refine (norm_smul_le _ _).trans ?_
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1, mul_right_comm]
private lemma pochhammerProduct_differentiable {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] (q : QParameter) (a : A) :
    Differentiable ℂ (pochhammerProduct q a) := by
  intro w
  let B := Metric.ball (0 : ℂ) (‖w‖ + 1)
  have hw : w ∈ B := by simp [B]
  let f := fun (r : ℕ) (s : ℂ) => -((s * (q.1 : ℂ) ^ r) • a)
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add (f := f) Metric.isOpen_ball
    ((summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left ((‖w‖ + 1) * ‖a‖))
    (Eventually.of_forall fun r s (hs : s ∈ B) => by
      have h := (show ‖s‖ < ‖w‖ + 1 by simpa [B] using hs).le
      dsimp only [f]
      rw [norm_neg]
      refine (norm_smul_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
      rw [mul_right_comm ‖s‖]
      gcongr
      exact pow_nonneg q.2.1.le _) (fun _ => by dsimp only [f]; fun_prop)
  have hd := hprod.differentiableOn (Eventually.of_forall fun s => by
    simp only [← Finset.prod_fn]
    exact DifferentiableOn.finsetProd fun _ _ => by dsimp only [f]; fun_prop) Metric.isOpen_ball
  change DifferentiableAt ℂ (fun s => ∏' r : ℕ, (1 - (s * (q.1 : ℂ) ^ r) • a)) w
  simpa only [f, ← sub_eq_add_neg] using
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
private def haarRatio {N : ℕ} (i j : Fin (N + 1)) : C(Fin (N + 1) → Θ, ℂ) :=
  ⟨fun z => haarPoint z i / haarPoint z j,
    ((fourier 1).continuous.comp (continuous_apply i)).div
      ((fourier 1).continuous.comp (continuous_apply j)) (fun _ => Circle.coe_ne_zero _)⟩
private lemma haarRatio_norm {N : ℕ} (i j : Fin (N + 1)) (z : Fin (N + 1) → Θ) :
    ‖haarRatio i j z‖ = 1 := by
  change ‖fourier 1 (z i) / fourier 1 (z j)‖ = _
  simp only [norm_div, fourier_apply, Circle.norm_coe, div_one]
private lemma pochhammerProduct_apply {N : ℕ} (q : QParameter) (w : ℂ) (i j : Fin (N + 1))
    (z : Fin (N + 1) → Θ) :
    pochhammerProduct q (haarRatio i j) w z = qPochhammerInf q (w * haarRatio i j z) := by
  have hm := pochhammerProduct_multipliable q (haarRatio i j) w
  change (∏' r : ℕ, (1 - (w * (q.1 : ℂ) ^ r) • haarRatio i j)) z = _
  rw [← ContinuousMap.tprod_apply hm z]
  simp [qPochhammerInf, smul_eq_mul, mul_right_comm w]
private def haarWeight (N : ℕ) (q : QParameter) (w : ℂ) : C(Fin (N + 1) → Θ, ℂ) :=
  ∏ i, ∏ j ∈ univ.erase i,
    pochhammerProduct q (haarRatio i j) 1 * Ring.inverse (pochhammerProduct q (haarRatio i j) w)
private lemma haarWeight_differentiable (N : ℕ) (q : QParameter) :
    DifferentiableOn ℂ (haarWeight N q) disk := by
  unfold haarWeight
  apply DifferentiableOn.fun_finsetProd
  intro i _
  apply DifferentiableOn.fun_finsetProd
  intro j _
  refine DifferentiableOn.mul (differentiableOn_const _) ((pochhammerProduct_differentiable q _).differentiableOn.inverse
    (fun w hw => ContinuousMap.isUnit_iff_forall_ne_zero _ |>.2 fun z => ?_))
  rw [pochhammerProduct_apply]
  apply qPochhammerInf_ne_zero
  simpa only [norm_mul, haarRatio_norm, mul_one] using ((show ‖w‖ < 1 by simpa [disk, Metric.mem_ball, dist_zero_right] using hw))
private lemma haarWeight_apply (N : ℕ) (q : QParameter) {w : ℂ} (hw : w ∈ disk)
    (z : Fin (N + 1) → Θ) :
    haarWeight N q w z = torusWeight q w (haarPoint z) := by
  have hu (i j : Fin (N + 1)) : IsUnit (pochhammerProduct q (haarRatio i j) w) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun y => by
      rw [pochhammerProduct_apply]
      exact qPochhammerInf_ne_zero q (by
        simpa only [norm_mul, haarRatio_norm, mul_one] using ((show ‖w‖ < 1 by simpa [disk, Metric.mem_ball, dist_zero_right] using hw)))
  unfold haarWeight torusWeight
  simp only [ContinuousMap.prod_apply, ContinuousMap.mul_apply]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  have h := Ring.inverse_unit (hu i j).unit
  rw [IsUnit.unit_spec] at h
  rw [h, pochhammerProduct_apply]
  have hinv : (↑((hu i j).unit⁻¹) : C(Fin (N + 1) → Θ, ℂ)) z =
      (qPochhammerInf q (w * haarRatio i j z))⁻¹ := by
    have hh := congrArg (fun f : C(Fin (N + 1) → Θ, ℂ) => f z) ((hu i j).unit.mul_inv)
    simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, IsUnit.unit_spec,
      pochhammerProduct_apply] at hh
    exact eq_inv_of_mul_eq_one_right hh
  rw [hinv]
  simp [haarRatio, div_eq_mul_inv]
private def haarIntegral (N : ℕ) : C(Fin (N + 1) → Θ, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 torusHaar ℂ)
private lemma haarIntegral_apply (N : ℕ) (f : C(Fin (N + 1) → Θ, ℂ)) :
    Integrable f torusHaar ∧ haarIntegral N f = ∫ z, f z ∂torusHaar :=
  ⟨f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (L1.integral_eq' ℂ _).symm.trans ((L1.integral_eq_integral _).trans
      (integral_congr_ae (ContinuousMap.coeFn_toLp torusHaar f)))⟩

private lemma finite_haar_vacuum (N k : ℕ) (hk : 0 < k) (q : QParameter) :
    qFactorial ((q.1 : ℂ) ^ k) (N + 1) * haarIntegral N (haarWeight N q ((q.1 : ℂ) ^ k)) =
      ((N + 1).factorial : ℂ) *
        (qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1)) := by
  classical
  have hkdisk : (q.1 : ℂ) ^ k ∈ disk := by
    change dist ((q.1 : ℂ) ^ k) 0 < 1
    rw [dist_zero_right, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact pow_lt_one₀ q.2.1.le q.2.2 hk.ne'
  rw [(haarIntegral_apply _ _).2]
  simp_rw [haarWeight_apply N q hkdisk]
  have hD := integral_torus_dyson_product N k hk q
  change Integrable (fun z => dysonWeight q k (haarPoint (N := N) z)) torusHaar ∧
    (∫ z, dysonWeight q k (haarPoint (N := N) z) ∂torusHaar) = _ at hD
  have hperm (e : Equiv.Perm (Fin (N + 1))) :=
    measurePreserving_piCongrLeft (fun _ : Fin (N + 1) =>
      AddCircle.haarAddCircle (T := 2 * Real.pi)) e.symm
  rw [← integral_const_mul]
  have hs (z : Fin (N + 1) → Θ) := symmetrize_dyson N k hk q (haarPoint z)
    (fun i => Circle.norm_coe _)
  simp_rw [← hs]
  have he (e : Equiv.Perm (Fin (N + 1))) (z : Fin (N + 1) → Θ) :
      haarPoint (MeasurableEquiv.piCongrLeft (fun _ => Θ) e.symm z) = haarPoint z ∘ e := by
    funext i
    rw [haarPoint, Function.comp_apply, haarPoint, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hI (e : Equiv.Perm (Fin (N + 1))) :
      Integrable (fun z => dysonWeight q k (haarPoint (N := N) z ∘ e)) torusHaar := by
    have h := ((hperm e).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hD.1
    change Integrable (fun z => dysonWeight q k (haarPoint (MeasurableEquiv.piCongrLeft
      (fun _ => Θ) e.symm z))) torusHaar at h
    simpa only [he] using h
  rw [integral_finsetSum _ (fun e _ => hI e)]
  have h (e : Equiv.Perm (Fin (N + 1))) :
      (∫ z, dysonWeight q k (haarPoint z ∘ e) ∂torusHaar) =
        qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1) :=
    by simpa only [he] using ((hperm e).integral_comp' (fun z => dysonWeight q k (haarPoint z))).trans hD.2
  simp [h, Fintype.card_perm]
private def tail (q : QParameter) (w : ℂ) := qPochhammerInf q ((q.1 : ℂ) * w)
private lemma tail_ne_zero (q : QParameter) {w : ℂ} (hw : ‖w‖ ≤ 1) : tail q w ≠ 0 := by
  apply qPochhammerInf_ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
  exact (mul_le_of_le_one_right q.2.1.le hw).trans_lt q.2.2
private lemma tail_differentiable (q : QParameter) : Differentiable ℂ (tail q) := by
  have h := pochhammerProduct_differentiable q (1 : ℂ)
  have he (w : ℂ) : pochhammerProduct q (1 : ℂ) w = qPochhammerInf q w := by
    simp [pochhammerProduct, qPochhammerInf, smul_eq_mul]
  have hp : Differentiable ℂ (qPochhammerInf q) := by
    rw [← show pochhammerProduct q (1 : ℂ) = qPochhammerInf q from funext he]
    exact h
  exact hp.comp (Differentiable.mul (differentiable_const _) differentiable_id)
private def vacuumRatio (N : ℕ) (q : QParameter) (w : ℂ) :=
  tail q w ^ (N + 1) / (tail q (w ^ (N + 1)) * tail q 1 ^ N)
private lemma norm_q_pow (q : QParameter) (k : ℕ) : ‖(q.1 : ℂ) ^ k‖ = q.1 ^ k := by
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
private lemma vacuumRatio_pow (N k : ℕ) (q : QParameter) :
    vacuumRatio N q ((q.1 : ℂ) ^ k) =
      qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1) := by
  have h (m : ℕ) : tail q ((q.1 : ℂ) ^ m) ≠ 0 :=
    tail_ne_zero q (by rw [norm_q_pow]; exact pow_le_one₀ q.2.1.le q.2.2.le)
  have hs (m : ℕ) : qPochhammer q q.1 m * tail q ((q.1 : ℂ) ^ m) = tail q 1 := by
    simpa [tail, pow_succ'] using qPochhammer_mul_tail q m
  have he (m : ℕ) : qPochhammer q q.1 m = tail q 1 / tail q ((q.1 : ℂ) ^ m) :=
    (eq_div_iff (h m)).mpr (hs m)
  unfold vacuumRatio
  rw [← pow_mul, Nat.mul_comm k, he k, he ((N + 1) * k), div_pow, pow_succ _ N]
  field_simp [h, tail_ne_zero q (w := 1) (by simp)]
  ring
private lemma analytic_vacuum (N : ℕ) (q : QParameter) {w : ℂ} (hw : w ∈ disk) :
    qFactorial w (N + 1) * haarIntegral N (haarWeight N q w) =
      ((N + 1).factorial : ℂ) * vacuumRatio N q w := by
  let f := fun s => qFactorial s (N + 1) * haarIntegral N (haarWeight N q s)
  let g := fun s => ((N + 1).factorial : ℂ) * vacuumRatio N q s
  have hF : DifferentiableOn ℂ f disk := by
    dsimp only [f]
    apply DifferentiableOn.mul
    · unfold qFactorial qInteger
      fun_prop
    · exact (haarIntegral N).differentiable.comp_differentiableOn (haarWeight_differentiable N q)
  have hG : DifferentiableOn ℂ g disk := by
    unfold g vacuumRatio
    refine DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.div
      ((tail_differentiable q).pow _).differentiableOn
      (((tail_differentiable q).comp (differentiable_id.pow _)).mul_const _).differentiableOn
      (fun s hs => mul_ne_zero (tail_ne_zero q ?_) (pow_ne_zero _ (tail_ne_zero q (w := 1) (by simp)))))
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (show ‖s‖ < 1 by
      simpa [disk, Metric.mem_ball, dist_zero_right] using hs).le
  have hd : IsOpen disk := Metric.isOpen_ball
  have hzero : (0 : ℂ) ∈ disk := by simp [disk]
  -- The points q^k accumulate inside the disk, where both expressions are holomorphic.
  have hseq : Tendsto (fun k : ℕ => (q.1 : ℂ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
      exact q.2.2)
  have hcl : (0 : ℂ) ∈ closure ({s | f s = g s} \ {0}) := by
    apply mem_closure_of_tendsto hseq
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    refine ⟨?_, pow_ne_zero _ (Complex.ofReal_ne_zero.mpr q.2.1.ne')⟩
    change qFactorial ((q.1 : ℂ) ^ k) (N + 1) *
      haarIntegral N (haarWeight N q ((q.1 : ℂ) ^ k)) =
      ((N + 1).factorial : ℂ) * vacuumRatio N q ((q.1 : ℂ) ^ k)
    rw [vacuumRatio_pow]
    exact finite_haar_vacuum N k hk q
  exact (hF.analyticOnNhd hd).eqOn_of_preconnected_of_mem_closure (hG.analyticOnNhd hd)
    (convex_ball _ _).isPreconnected hzero hcl hw
private lemma vacuum_norm_product (N : ℕ) (q : QParameter) (t : TParameter) :
    macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ *
      qFactorial (t.1 : ℂ) (N + 1) = vacuumRatio N q t.1 := by
  let w := (t.1 : ℂ)
  let A (m : ℕ) := qPochhammerInf q (w ^ (m + 1))
  let B (m : ℕ) := tail q (w ^ m)
  have hw : ‖w‖ < 1 := by simpa [w, Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2
  have hA (m) : A m ≠ 0 := qPochhammerInf_ne_zero q
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (Nat.succ_ne_zero m))
  have hB (m) : B m ≠ 0 := tail_ne_zero q
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw.le)
  have hsplit (m : ℕ) : A m = (1 - w ^ (m + 1)) * B (m + 1) := by
    simpa [A, B, tail, qPochhammer, mul_comm (w ^ (m + 1)) (q.1 : ℂ)] using
      (qPochhammer_mul_tail_arg q (w ^ (m + 1)) 1).symm
  -- Group equal gaps by row and cancel the consecutive infinite products.
  have hR :
      macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ =
        ∏ r ∈ range N, A 0 * B (r + 1) / (A (r + 1) * B 0) := by
    unfold macdonaldTorusNormSq
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]
    have hR (i j : Fin (N + 1)) (hij : i < j) : (j : ℕ) - i - 1 + 1 = (j : ℕ) - i := by
      have : (i : ℕ) < j := hij
      omega
    trans ∏ i : Fin (N + 1), ∏ j ∈ univ.filter (i < ·),
      A ((j : ℕ) - i - 1) * B ((j : ℕ) - i) / (A ((j : ℕ) - i) * B ((j : ℕ) - i - 1))
    · apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j hj
      simp only [A, B, tail, w, hR i j (mem_filter.mp hj).2]
    rw [prod_torus_index_gaps (fun m => A (m - 1) * B m / (A m * B (m - 1))) N]
    apply prod_congr rfl
    intro r _
    simp only [Nat.add_sub_cancel]
    exact prod_torus_factor_ratios A B hA hB (r + 1)
  have hrow (r : ℕ) : (A 0 * B (r + 1) / (A (r + 1) * B 0)) * qInteger w (r + 2) =
      B 1 * B (r + 1) / (B (r + 2) * B 0) := by
    field_simp [hA, hB]
    rw [hsplit 0, hsplit (r + 1), pow_one, ← qInteger_mul]
    ring
  rw [hR, qFactorial, prod_range_succ', show qInteger w 1 = 1 by simp [qInteger],
    mul_one, ← prod_mul_distrib]
  change (∏ r ∈ range N, (A 0 * B (r + 1) / (A (r + 1) * B 0)) * qInteger w (r + 2)) = _
  simp_rw [hrow]
  calc
    _ = ∏ r ∈ range N, (B 1 / B 0) * (B (r + 1) / B (r + 2)) := by
      apply prod_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range]
      have h := prod_torus_factor_ratios (fun r => B (r + 1)) (fun _ => 1)
        (fun r => hB _) (fun _ => one_ne_zero) N
      simp only [mul_one] at h
      rw [h]
      simp only [zero_add, B, pow_zero, pow_one, vacuumRatio, w]
      rw [div_pow, pow_succ]
      ring

/-- The normalization of the constant polynomial, Borodin–Corwin `9ex1d`
at the empty partition. -/
theorem macdonald_torus_vacuum_norm (N : ℕ) (q : QParameter) (t : TParameter) :
    let F := torusPairIntegrand N q t (fun _ => 1) (fun _ => 1)
    IntegrableOn F (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) =
        macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
  dsimp only
  refine ⟨integrableOn_torusPairIntegrand N q t continuous_const continuous_const, ?_⟩
  have ht : (t.1 : ℂ) ∈ disk := by
    change dist (t.1 : ℂ) 0 < 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2
  have hp (θ : Fin (N + 1) → ℝ) (i) :
      haarPoint (fun j => (θ j : Θ)) i = torusPoint θ i := by
    rw [haarPoint, fourier_coe_apply, torusPoint, Int.cast_one, mul_one, Complex.ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero]
    push_cast
    ring
  -- The angle volume from Haar transfer cancels the angle normalization.
  have hH := (integral_torus_eq_haar N (haarWeight N q t.1) (haarWeight N q t.1).continuous).2.2
  have hW (θ : Fin (N + 1) → ℝ) :
      haarWeight N q t.1 (fun j => (θ j : Θ)) = macdonaldTorusWeight N q t θ := by
    rw [haarWeight_apply N q ht]
    simp [torusWeight, macdonaldTorusWeight, hp]
  simp_rw [hW] at hH
  simp only [torusPairIntegrand, star_one, one_mul]
  rw [integral_div, hH, ← (haarIntegral_apply _ _).2]
  have hF : qFactorial (t.1 : ℂ) (N + 1) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro r _ hz
    have h := qInteger_mul (t.1 : ℂ) (r + 1)
    rw [hz, mul_zero, eq_comm, sub_eq_zero] at h
    have hh := pow_lt_one₀ t.2.1 t.2.2 (Nat.succ_ne_zero r)
    have hr : t.1 ^ (r + 1) = 1 := by exact_mod_cast h.symm
    rw [hr] at hh
    exact (lt_irrefl 1) hh
  -- The identity theorem extends the finite calculation from the powers of q.
  have h := analytic_vacuum N q ht
  rw [← vacuum_norm_product N q t] at h
  have hI := mul_left_cancel₀ hF (by linear_combination h :
    qFactorial (t.1 : ℂ) (N + 1) * haarIntegral N (haarWeight N q t.1) =
      qFactorial (t.1 : ℂ) (N + 1) * (((N + 1).factorial : ℂ) *
        macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩))
  rw [hI]
  field_simp [Real.pi_ne_zero, Nat.factorial_ne_zero]

end

end PathLaws.Macdonald
