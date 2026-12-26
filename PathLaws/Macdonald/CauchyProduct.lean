module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Log
public import PathLaws.Macdonald.Defs.Cauchy
public import PathLaws.Macdonald.QPochhammer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Connected.Separation

/-! Coefficient comparison for the product and power-sum Cauchy kernels. -/

@[expose] public section

open KPZErgodicity.GridTail PowerSeries
open scoped BigOperators PowerSeries

namespace PathLaws.Macdonald

noncomputable section

private theorem const_monomial_pos {R : Type*} [CommRing R] (c : R) {n : ℕ}
    (hn : n ≠ 0) : constantCoeff (C c * X ^ n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_C_mul_X_pow, ite_eq_right (Ne.symm hn)]

private theorem coeff_subst_C_mul_X_pow {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : PowerSeries R) (c : S) {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    coeff n (f.subst (C c * X ^ r)) =
      if r ∣ n then c ^ (n / r) * algebraMap R S (coeff (n / r) f) else 0 := by
  have hs : HasSubst (C c * X ^ r) :=
    HasSubst.of_constantCoeff_zero' (const_monomial_pos c hr)
  rw [coeff_subst' hs]
  split_ifs with h
  · rw [finsum_eq_single _ (n / r)]
    · rw [mul_pow, ← map_pow, ← pow_mul, Nat.mul_div_cancel' h, coeff_C_mul_X_pow,
        ite_eq_left rfl, Algebra.smul_def, mul_comm]
    · intro j hj
      have hn : n ≠ r * j := by
        intro he
        apply hj
        rw [he, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hr)]
      rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul_X_pow, ite_eq_right hn, smul_zero]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro j
    have hn : n ≠ r * j := fun he => h ⟨j, he⟩
    rw [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul_X_pow, ite_eq_right hn, smul_zero]

private theorem subst_C_mul_X {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : PowerSeries R) (c : S) :
    f.subst (C c * X) = rescale c (PowerSeries.map (algebraMap R S) f) := by
  ext n
  simpa [coeff_rescale] using coeff_subst_C_mul_X_pow f c (r := 1) one_ne_zero n

private theorem exp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp R).subst (f + g) = (exp R).subst f * (exp R).subst g := by
  let e : PowerSeries R := exp R
  -- Both sides solve the same formal differential equation with constant term one.
  have deriv (u : PowerSeries R) (hu : constantCoeff u = 0) :
      d⁄dX (e.subst u) = e.subst u * d⁄dX u := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hu)]
    simp only [e, derivative_exp]
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  let F := e.subst (f + g) - e.subst f * e.subst g
  have hF : constantCoeff F = 0 := by
    simp only [F, map_sub, map_mul]
    simp only [constantCoeff_eq]
    rw [constantCoeff_subst_of_constantCoeff_zero hfg,
      constantCoeff_subst_of_constantCoeff_zero hf, constantCoeff_subst_of_constantCoeff_zero hg]
    simp [e]
  have hD : d⁄dX F = F * (d⁄dX f + d⁄dX g) := by
    simp only [F, map_sub, Derivation.leibniz, smul_eq_mul, deriv _ hf, deriv _ hg,
      deriv _ hfg, map_add]
    ring
  -- The differential equation determines each coefficient from smaller indices.
  suffices hz : F = 0 by exact sub_eq_zero.mp hz
  have : IsAddTorsionFree R := IsAddTorsionFree.of_module_rat R
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hF
    | succ n =>
      have h := congrArg (coeff n) hD
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at h
      · rw [map_zero]
        exact (smul_right_inj (M := R) (Nat.succ_ne_zero n)).mp (by
          simpa only [nsmul_eq_mul, Nat.cast_succ, mul_comm, mul_zero, zero_mul] using h)
      · intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), map_zero, zero_mul]

private theorem exp_subst_sum {R ι : Type*} [CommRing R] [Algebra ℚ R]
    (s : Finset ι) (f : ι → PowerSeries R) (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    (exp R).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp R).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]
             rw [subst_zero_eq_C_constantCoeff, constantCoeff_exp]; simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, constantCoeff (f j) = 0 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, exp_subst_add
      (hf i (Finset.mem_insert_self i s)) (by rw [map_sum]; exact Finset.sum_eq_zero hs), ih hs]

private def cauchyLog (q : QParameter) (t : TParameter) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else
    (1 - (t.1 : ℂ) ^ n) / ((n : ℂ) * (1 - (q.1 : ℂ) ^ n))

private theorem const_cauchyLog (q : QParameter) (t : TParameter) :
    constantCoeff (cauchyLog q t) = 0 := by
  simp [cauchyLog]

private theorem one_sub_q_pow_ne_zero (q : QParameter) {n : ℕ} (hn : n ≠ 0) :
    (1 : ℂ) - (q.1 : ℂ) ^ n ≠ 0 := by
  have h := pow_lt_one₀ q.2.1.le q.2.2 hn
  exact_mod_cast (sub_pos.mpr h).ne'

private theorem qPochhammer_self_ne_zero (q : QParameter) (n : ℕ) :
    qPochhammer q (q.1 : ℂ) n ≠ 0 := by
  have h : qPochhammerInf q (q.1 : ℂ) ≠ 0 := by
    apply qPochhammerInf_ne_zero
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1] using q.2.2
  intro hz
  apply h
  rw [← qPochhammer_mul_tail q n, hz, zero_mul]

private theorem qBinomialCoeff_recurrence (q : QParameter) (t : TParameter) (n : ℕ) :
    qBinomialCoeff q (t.1 : ℂ) (n + 1) * (1 - (q.1 : ℂ) ^ (n + 1)) =
      qBinomialCoeff q (t.1 : ℂ) n * (1 - (t.1 : ℂ) * (q.1 : ℂ) ^ n) := by
  unfold qBinomialCoeff
  have h (c : ℂ) : qPochhammer q c (n + 1) =
      qPochhammer q c n * (1 - c * (q.1 : ℂ) ^ n) := Finset.prod_range_succ _ _
  rw [h (t.1 : ℂ), h (q.1 : ℂ), ← pow_succ']
  field_simp [qPochhammer_self_ne_zero q n, one_sub_q_pow_ne_zero q (Nat.succ_ne_zero n)]

private theorem exp_log_rescale (c : ℂ) :
    (exp ℂ).subst (rescale c (log ℂ)) = 1 + C c * X := by
  have h : HasSubst (C c * X) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [← show (log ℂ).subst (C c * X) = rescale c (log ℂ) by simp [subst_C_mul_X],
    ← subst_comp_subst_apply HasSubst.log h, subst_exp_log,
    subst_add h, ← coe_substAlgHom h, map_one, coe_substAlgHom, subst_X h]

private theorem exp_cauchyLog_shift (q : QParameter) (t : TParameter) :
    rescale (q.1 : ℂ) ((exp ℂ).subst (cauchyLog q t)) * (1 - C (t.1 : ℂ) * X) =
    (exp ℂ).subst (cauchyLog q t) * (1 - X) := by
  let L := cauchyLog q t
  let Q := (q.1 : ℂ)
  let T := (t.1 : ℂ)
  have hL : constantCoeff L = 0 := const_cauchyLog q t
  have hlog (c : ℂ) (n : ℕ) (hn : n ≠ 0) :
      coeff n (rescale (-c) (log ℂ)) = -(c ^ n) / n := by
    rw [coeff_rescale, coeff_log, ite_eq_right hn, map_div₀, map_pow, map_neg, map_one,
      map_natCast, ← mul_div_assoc, pow_succ]
    rw [← mul_assoc, ← mul_pow]
    simp
  -- Cancel the geometric denominator in the difference between the two logarithms.
  have hshift : rescale Q L + rescale (-T) (log ℂ) = L + rescale (-1) (log ℂ) := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp only [map_add, coeff_rescale, L, cauchyLog, coeff_mk, coeff_log, ite_true,
        mul_zero, add_zero]
    · rw [map_add, map_add, hlog T n hn, hlog 1 n hn, one_pow, coeff_rescale]
      change Q ^ n * coeff n (cauchyLog q t) + _ = coeff n (cauchyLog q t) + _
      simp only [cauchyLog, coeff_mk, ite_eq_right hn]
      field_simp [Nat.cast_ne_zero.mpr hn, one_sub_q_pow_ne_zero q hn]
      change Q ^ n * (1 - T ^ n) + _ = _
      ring
  have hconst (c : ℂ) (u : PowerSeries ℂ) (hu : constantCoeff u = 0) :
      constantCoeff (rescale c u) = 0 := by
    simpa [coeff_rescale, ← coeff_zero_eq_constantCoeff] using hu
  -- Exponentiate the shifted identity to obtain the q-binomial functional equation.
  have h := congrArg (fun f : PowerSeries ℂ => (exp ℂ).subst f) hshift
  rw [exp_subst_add (hconst Q L hL) (hconst _ _ constantCoeff_log),
    exp_subst_add hL (hconst _ _ constantCoeff_log), exp_log_rescale, exp_log_rescale] at h
  have hQ : HasSubst (C Q * X) := HasSubst.of_constantCoeff_zero' (by simp)
  have hcomp :
      PowerSeries.subst (R := ℂ) (C Q * X) ((exp ℂ).subst L) =
        (exp ℂ).subst (PowerSeries.subst (R := ℂ) (C Q * X) L) :=
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hL) hQ (exp ℂ)
  simp only [subst_C_mul_X, Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hcomp
  rw [← hcomp] at h
  simpa only [map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using h

/-- The coefficients are those of the q-binomial theorem, AAR Theorem 10.2.1,
as cited in Borodin–Corwin `qSec`. The formal one-factor comparison here is
derived from the q-shift and the constant coefficient. -/
private theorem exp_cauchyLog (q : QParameter) (t : TParameter) :
    (exp ℂ).subst (cauchyLog q t) = PowerSeries.mk (qBinomialCoeff q (t.1 : ℂ)) := by
  let L := cauchyLog q t
  let E : PowerSeries ℂ := (exp ℂ).subst L
  have hL : constantCoeff L = 0 := const_cauchyLog q t
  have hshiftE : rescale (q.1 : ℂ) E * (1 - C (t.1 : ℂ) * X) = E * (1 - X) :=
    exp_cauchyLog_shift q t
  -- The finite q-Pochhammer coefficients obey the same recursion and start at one.
  ext n
  change coeff n E = _
  rw [coeff_mk]
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, constantCoeff_eq]
    change MvPowerSeries.constantCoeff ((exp ℂ).subst L) = _
    rw [constantCoeff_subst_of_constantCoeff_zero hL]
    simp [qBinomialCoeff, qPochhammer]
  | succ n ih =>
    have he := congrArg (coeff (n + 1)) hshiftE
    simp only [mul_sub, mul_one, map_sub, coeff_rescale, ← mul_assoc,
      ] at he
    rw [← show (X : PowerSeries ℂ) ^ 1 = X from pow_one _, coeff_mul_X_pow,
      coeff_mul_X_pow, coeff_mul_C, coeff_rescale] at he
    rw [ih] at he
    apply mul_right_cancel₀ (one_sub_q_pow_ne_zero q (Nat.succ_ne_zero n))
    rw [qBinomialCoeff_recurrence, mul_sub, mul_one]
    linear_combination (norm := (simp only [pow_succ']; ring)) -he

private theorem coeff_exp_subst_congr {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (d : ℕ) (h : ∀ n ≤ d, coeff n f = coeff n g) :
    coeff d ((exp R).subst f) = coeff d ((exp R).subst g) := by
  have hp (k : ℕ) : ∀ n ≤ d, coeff n (f ^ k) = coeff n (g ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih _ (by omega), h _ (by omega)]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf), coeff_subst'
    (HasSubst.of_constantCoeff_zero' hg)]
  exact finsum_congr fun k => by rw [hp k d le_rfl]

/-- The product in Borodin–Corwin `eqn12`, with factors expanded as in `qSec`,
has, through degree `d`, the same formal coefficients as the subsequent
power-sum exponential, written as a product indexed by positive part sizes.
The degree variable is formal, and each alphabet product is represented by `z i`. -/
private theorem coeff_prod_qBinomial_eq_prod_exp {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Algebra ℂ R] [Fintype ι]
    (q : QParameter) (t : TParameter) (z : ι → R) (d : ℕ) :
    coeff d (∏ i, PowerSeries.mk fun n =>
      algebraMap ℂ R (qBinomialCoeff q (t.1 : ℂ) n) * z i ^ n) =
    coeff d (∏ r ∈ Finset.Icc 1 d, PowerSeries.mk fun n =>
      if r ∣ n then
        (algebraMap ℂ R ((1 - (t.1 : ℂ) ^ r) / ((r : ℂ) * (1 - (q.1 : ℂ) ^ r))) *
          ∑ i, z i ^ r) ^ (n / r) *
        algebraMap ℚ R (1 / ((n / r).factorial : ℚ))
      else 0) := by
  classical
  let L := cauchyLog q t
  let LR : PowerSeries R := PowerSeries.map (algebraMap ℂ R) L
  let U (i : ι) : PowerSeries R := LR.subst (C (z i) * X)
  let c (r : ℕ) : R :=
    algebraMap ℂ R ((1 - (t.1 : ℂ) ^ r) / ((r : ℂ) * (1 - (q.1 : ℂ) ^ r))) *
      ∑ i, z i ^ r
  let V (r : ℕ) : PowerSeries R := C (c r) * X ^ r
  have hzero : constantCoeff LR = 0 := by
    rw [← coeff_zero_eq_constantCoeff, show LR = PowerSeries.map (algebraMap ℂ R) L from rfl,
      coeff_map, coeff_zero_eq_constantCoeff, const_cauchyLog q t, map_zero]
  have hU (i : ι) : constantCoeff (U i) = 0 := by
    change MvPowerSeries.constantCoeff (LR.subst (C (z i) * X)) = 0
    rw [constantCoeff_subst_of_constantCoeff_zero
      (by rw [← constantCoeff_eq]; simp :
        MvPowerSeries.constantCoeff (C (z i) * X : PowerSeries R) = 0)]
    rw [hzero, map_zero]
  have hV (r : ℕ) (hr : r ∈ Finset.Icc 1 d) : constantCoeff (V r) = 0 :=
    const_monomial_pos (c r) (by have := (Finset.mem_Icc.mp hr).1; omega)
  -- Apply the one-factor q-binomial recurrence and add the logarithms.
  have hfactor (i : ι) :
      (exp R).subst (U i) = PowerSeries.mk fun n =>
        algebraMap ℂ R (qBinomialCoeff q (t.1 : ℂ) n) * z i ^ n := by
    have hz : HasSubst (C (z i) * X) := HasSubst.of_constantCoeff_zero' (by simp)
    have hL : HasSubst L := HasSubst.of_constantCoeff_zero' (const_cauchyLog q t)
    have hLR : HasSubst LR := HasSubst.of_constantCoeff_zero' hzero
    have hm : PowerSeries.map (algebraMap ℂ R) ((exp ℂ).subst L) =
        (PowerSeries.map (algebraMap ℂ R) (exp ℂ)).subst LR :=
      PowerSeries.map_subst (h := algebraMap ℂ R) hL (exp ℂ)
    rw [PowerSeries.map_exp] at hm
    have h := hm.symm.trans (congrArg (PowerSeries.map (algebraMap ℂ R)) (exp_cauchyLog q t))
    let v : PowerSeries R := C (z i) * X
    have hcomp := subst_comp_subst_apply (R := R) (S := R) (T := R)
      (a := LR) (b := v) hLR hz (exp R)
    change (exp R).subst (LR.subst v) = _
    rw [← hcomp, h]
    change (PowerSeries.map (algebraMap ℂ R)
      (PowerSeries.mk (qBinomialCoeff q (t.1 : ℂ)))).subst (C (z i) * X) = _
    rw [subst_C_mul_X]
    ext n
    simp only [coeff_rescale, coeff_map, coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply, mul_comm]
  simp_rw [← hfactor, ← exp_subst_sum Finset.univ U (fun i _ => hU i)]
  -- Collect powers of the degree variable through degree d.
  have hcoeff (n : ℕ) (hn : n ≤ d) : coeff n (∑ i, U i) =
      coeff n (∑ r ∈ Finset.Icc 1 d, V r) := by
    simp only [map_sum, U, V, subst_C_mul_X, coeff_rescale, coeff_map,
      coeff_C_mul_X_pow, Finset.sum_ite_eq, LR, L, cauchyLog, coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : n = 0
    · subst n
      simp
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hn⟩), ite_eq_right hz]
      dsimp only [c]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [coeff_exp_subst_congr (d := d) (h := hcoeff), exp_subst_sum _ _ hV]
  · congr 1
    apply Finset.prod_congr rfl
    intro r hr
    have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    ext n
    simp only [V, coeff_subst_C_mul_X_pow _ _ hr0, coeff_exp, coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, c]
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hU i
  · rw [map_sum]
    exact Finset.sum_eq_zero hV

open Finset

private def homogeneousSeries {σ : Type*} :
    MvPowerSeries σ ℂ →+* PowerSeries (MvPowerSeries σ ℂ) where
  toFun f := PowerSeries.mk fun d => MvPowerSeries.homogeneousComponent d f
  map_zero' := by ext d; simp [PowerSeries.coeff_mk]
  map_one' := by
    classical
    apply PowerSeries.ext
    intro d
    apply MvPowerSeries.ext
    intro a
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPowerSeries.coeff_homogeneousComponent]
    by_cases ha : a = 0 <;> by_cases hd : d = 0 <;>
      simp [ha, hd, eq_comm (a := 0), MvPowerSeries.coeff_one, Finsupp.degree_eq_zero_iff]
  map_add' f g := by
    apply PowerSeries.ext
    intro d
    simp only [PowerSeries.coeff_mk, map_add]
  map_mul' f g := by
    classical
    apply PowerSeries.ext
    intro d
    apply MvPowerSeries.ext
    intro a
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_mul]
    simp_rw [map_sum, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_homogeneousComponent]
    rw [sum_comm]
    by_cases hd : a.degree = d
    · rw [ite_eq_left hd]
      apply sum_congr rfl
      intro b hb
      have hab : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hdeg : b.1.degree + b.2.degree = d := by
        rw [← map_add, hab, hd]
      rw [sum_eq_single (b.1.degree, b.2.degree)]
      · simp
      · intro c _ hc
        by_cases h₁ : b.1.degree = c.1
        · have h₂ : b.2.degree ≠ c.2 := fun h₂ => hc (Prod.ext h₁.symm h₂.symm)
          simp [h₂]
        · simp [h₁]
      · intro hc
        exact (hc (Finset.HasAntidiagonal.mem_antidiagonal.mpr hdeg)).elim
    · rw [ite_eq_right hd, sum_eq_zero]
      intro b hb
      apply sum_eq_zero
      intro c hc
      have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hcd := Finset.HasAntidiagonal.mem_antidiagonal.mp hc
      by_cases h₁ : b.1.degree = c.1
      · have h₂ : b.2.degree ≠ c.2 := by
          intro h₂
          apply hd
          rw [← hab, map_add, h₁, h₂, hcd]
        simp [h₂]
      · simp [h₁]

private def cauchyFactor {σ : Type*} [DecidableEq σ] (j : σ) (c : ℂ) (b : ℕ → ℂ) :
    MvPowerSeries σ ℂ :=
  fun a => if a = Finsupp.single j (a j) then b (a j) * c ^ (a j) else 0

private theorem coeff_homogeneousSeries_factor {σ : Type*} [DecidableEq σ] (j : σ) (c : ℂ)
    (b : ℕ → ℂ) :
    homogeneousSeries (cauchyFactor j c b) =
    PowerSeries.mk fun n =>
      algebraMap ℂ (MvPowerSeries σ ℂ) (b n) * (MvPowerSeries.C c * MvPowerSeries.X j) ^ n := by
  classical
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  change MvPowerSeries.coeff a (PowerSeries.coeff n
    (PowerSeries.mk fun k => MvPowerSeries.homogeneousComponent k (cauchyFactor j c b))) = _
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, MvPowerSeries.coeff_homogeneousComponent,
    mul_pow, ← map_pow, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, Algebra.algebraMap_self, RingHom.id_apply]
  change (if a.degree = n then
      (if a = Finsupp.single j (a j) then b (a j) * c ^ (a j) else 0) else 0) = _
  by_cases h : a = Finsupp.single j n
  · subst a
    simp
  · rw [ite_eq_right h, mul_zero]
    split_ifs with hdeg ha
    · exfalso
      apply h
      have hn : a j = n := by
        rw [ha, Finsupp.degree_single] at hdeg
        simpa using hdeg
      rwa [hn] at ha
    · rfl
    · rfl

open scoped PowerSeries.WithPiTopology in
private theorem partition_genFun_factor_eq_mk {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (f : ℕ → ℕ → R) {r : ℕ} (hr : 0 < r)
    (hzero : f r 0 = 1) :
    (1 : PowerSeries R) + ∑' j : ℕ, f r (j + 1) • X ^ (r * (j + 1)) =
      PowerSeries.mk (fun n => if r ∣ n then f r (n / r) else 0) := by
  ext n
  rw [map_add, (Nat.Partition.summable_genFun_term' f hr.ne').map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff R n), coeff_mk, coeff_one]
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  -- Positive multiplicity j + 1 contributes only in degree r * (j + 1).
  by_cases hn : n = 0
  · subst n
    have hpos (j : ℕ) : 0 ≠ r * (j + 1) := (Nat.mul_pos hr (Nat.succ_pos j)).ne
    simp [hpos, hzero]
  · rw [ite_eq_right hn, zero_add]
    by_cases hd : r ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := fun h => hn (by rw [h, mul_zero])
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
      rw [ite_eq_left (dvd_mul_right r (j + 1)), Nat.mul_div_cancel_left _ hr]
      rw [tsum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro k hk
        exact ite_eq_right (fun h => hk (Nat.succ_inj.mp (mul_left_cancel₀ hr.ne' h).symm))
    · rw [ite_eq_right hd]
      rw [tsum_congr (g := fun _ : ℕ => (0 : R)) fun j =>
        ite_eq_right (fun h => hd ⟨j + 1, h⟩), tsum_zero]

open scoped PowerSeries.WithPiTopology in
private theorem coeff_prod_exp_partitions {R : Type*} [CommRing R] [Algebra ℚ R]
    (c : ℕ → R) (d : ℕ) :
    PowerSeries.coeff d (∏ r ∈ Icc 1 d, PowerSeries.mk fun n =>
      if r ∣ n then c r ^ (n / r) * algebraMap ℚ R (1 / ((n / r).factorial : ℚ)) else 0) =
    ∑ ν : Nat.Partition d, ∏ r ∈ ν.parts.toFinset,
      c r ^ ν.parts.count r * algebraMap ℚ R (1 / ((ν.parts.count r).factorial : ℚ)) := by
  classical
  -- The product topology on formal series uses discrete coefficients here.
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let weight (r m : ℕ) := c r ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ))
  let f (r m : ℕ) := if r ∈ Icc 1 d then weight r m else 0
  -- Set the weights above d to zero so the partition generating product is finite.
  have hgen := (Nat.Partition.hasProd_genFun f).tprod_eq
  rw [tprod_eq_prod (s := range d)] at hgen
  · have hshift : (range d).map (addRightEmbedding 1) = Icc 1 d := by
      rw [range_eq_Ico, map_add_right_Ico, zero_add, Ico_add_one_right_eq_Icc]
    have hprod :
        (∏ r ∈ Icc 1 d, PowerSeries.mk fun n => if r ∣ n then weight r (n / r) else 0) =
          Nat.Partition.genFun f := by
      refine Eq.trans ?_ hgen
      rw [← hshift, prod_map]
      apply prod_congr rfl
      intro i hi
      have hir : i + 1 ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hi)⟩
      have hzero : f (i + 1) 0 = 1 := by
        simp only [f, ite_eq_left hir, weight, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, map_one, mul_one]
      rw [partition_genFun_factor_eq_mk f (Nat.succ_pos i) hzero]
      simp only [f, ite_eq_left hir, addRightEmbedding_apply]
    change coeff d (∏ r ∈ Icc 1 d, PowerSeries.mk fun n =>
      if r ∣ n then weight r (n / r) else 0) = _
    rw [hprod, Nat.Partition.coeff_genFun]
    apply sum_congr rfl
    intro ν _
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    apply prod_congr rfl
    intro r hr
    have hpart := Multiset.mem_toFinset.mp hr
    exact ite_eq_left (mem_Icc.mpr ⟨ν.parts_pos hpart, ν.le_of_mem_parts hpart⟩)
  · intro i hi
    have hir : i + 1 ∉ Icc 1 d := by
      simp only [mem_range] at hi
      simp only [mem_Icc]
      omega
    simp only [f, ite_eq_right hir, zero_smul, tsum_zero, add_zero]

private theorem partition_exp_term (q : QParameter) (t : TParameter) {d : ℕ}
    (ν : Nat.Partition d) {ι σ : Type*} [Fintype ι] [Fintype σ] (x : ι → ℂ) :
    (∏ r ∈ ν.parts.toFinset,
      (algebraMap ℂ (MvPowerSeries σ ℂ)
        ((1 - (t.1 : ℂ) ^ r) / ((r : ℂ) * (1 - (q.1 : ℂ) ^ r))) *
        ∑ p : ι × σ, (MvPowerSeries.C (x p.1) * MvPowerSeries.X p.2) ^ r) ^
          ν.parts.count r *
        algebraMap ℚ (MvPowerSeries σ ℂ) (1 / ((ν.parts.count r).factorial : ℚ))) =
    MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C
      ((ν.parts.map (fun r => ∑ i, x i ^ r)).prod / macdonaldZ q t ν) *
      MvPolynomial.psumPart σ ℂ ν) := by
  classical
  -- Separate the alphabet sums, and collect each repeated power sum by its multiplicity.
  have hsum (r : ℕ) : (∑ p : ι × σ, (MvPowerSeries.C (x p.1) * MvPowerSeries.X p.2) ^ r) =
      MvPowerSeries.C (∑ i, x i ^ r) * ∑ j : σ, MvPowerSeries.X j ^ r := by
    simp only [Fintype.sum_prod_type, mul_pow, ← map_pow, ← Finset.mul_sum,
      map_sum, Finset.sum_mul]
  rw [MvPolynomial.psumPart, Finset.prod_multiset_map_count, Finset.prod_multiset_map_count,
    macdonaldZ, ← Finset.prod_div_distrib, map_mul]
  simp only [map_prod, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro r _
  rw [hsum, MvPolynomial.psum, map_pow]
  simp only [map_sum, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, map_div₀, map_one, map_natCast]
  simp only [← map_pow (MvPowerSeries.C (R := ℂ)), ← map_sum (MvPowerSeries.C (R := ℂ))]
  let P : ℂ := ∑ i, x i ^ r
  let S : MvPowerSeries σ ℂ := ∑ j : σ, MvPowerSeries.X j ^ r
  let A : ℂ := 1 - (t.1 : ℂ) ^ r
  let B : ℂ := (r : ℂ) * (1 - (q.1 : ℂ) ^ r)
  let m := ν.parts.count r
  change (MvPowerSeries.C (A / B) * (MvPowerSeries.C P * S)) ^ m *
      MvPowerSeries.C (1 / (m.factorial : ℂ)) =
    MvPowerSeries.C (P ^ m / ((B / A) ^ m * (m.factorial : ℂ))) * S ^ m
  rw [← mul_assoc, ← map_mul, mul_pow, ← map_pow, mul_right_comm, ← map_mul]
  congr 2
  rw [div_eq_mul_inv (P ^ m), mul_inv_rev, ← inv_pow, inv_div]
  simp only [div_eq_mul_inv, one_mul, mul_pow, inv_pow]
  ring

/-- The product in Borodin–Corwin `eqn12` and the subsequent power-sum
exponential have the same formal coefficients in every degree, with evaluation
in the first alphabet. -/
theorem coeff_macdonaldCauchyProduct (M N : ℕ) (q : QParameter) (t : TParameter)
    (x : Fin (M + 1) → ℂ) (a : Fin (N + 1) →₀ ℕ) :
    MvPowerSeries.coeff a (macdonaldCauchyProduct q t x) =
      (macdonaldCauchyDegree (a.sum fun _ n => n) q t x).coeff a := by
  classical
  let d := a.degree
  -- Insert a formal degree variable into the product side of the kernel.
  have hdegree :
      PowerSeries.coeff d (homogeneousSeries (macdonaldCauchyProduct q t x)) =
        MvPolynomial.coeToMvPowerSeries.ringHom
          (macdonaldCauchyDegree (N := N) d q t x) := by
    change PowerSeries.coeff d (homogeneousSeries (∏ i : Fin (M + 1), ∏ j : Fin (N + 1),
      cauchyFactor j (x i) (qBinomialCoeff q (t.1 : ℂ)))) = _
    simp only [map_prod, coeff_homogeneousSeries_factor]
    rw [← Fintype.prod_prod_type', coeff_prod_qBinomial_eq_prod_exp, coeff_prod_exp_partitions]
    -- Collect the exponential's coefficients by multiplicity, giving the denominator z_ν.
    rw [macdonaldCauchyDegree, map_sum]
    exact sum_congr rfl fun ν _ => partition_exp_term q t ν x
  have h := congrArg (MvPowerSeries.coeff a) hdegree
  simpa only [homogeneousSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, MvPowerSeries.coeff_homogeneousComponent, d, ite_true,
    Finsupp.degree_apply, Finsupp.sum,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe] using h

end

end PathLaws.Macdonald
