module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Macdonald.QPochhammer
public import PathLaws.Polymer.OCY.QWhittakerPlancherelProbability
public import PathLaws.Polymer.OCY.QWhittakerLimitAux
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import PathLaws.Whittaker.Measure
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! # The zero-drift Plancherel q-Whittaker specialization -/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
open PathLaws.Macdonald (partitionSize)

noncomputable section

/-- The row trace in Borodin–Corwin `epsreceqn` has zero total logarithmic shift. -/
theorem qWhittaker_rescale_sum (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    (∑ i, qWhittakerRescale N τ ε lam i) =
      ε.1 * (partitionSize lam : ℝ) - (N + 1 : ℝ) * (τ.1 / ε.1) := by
  have hs : (∑ i : Fin (N + 1), (i.val : ℝ)) * 2 = (N + 1 : ℝ) * N := by
    rw [Fin.sum_univ_eq_sum_range, ← Nat.cast_sum]
    exact_mod_cast (by simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (N + 1))
  have hlog : ∑ i : Fin (N + 1), ((N : ℝ) - 2 * i.val) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    linarith only [hs]
  unfold qWhittakerRescale partitionSize
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hlog, zero_mul, add_zero, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [ε.2.ne']

private theorem qWhittaker_scaled_gap (ε : PositiveTime) (d : ℕ) :
    (qWhittakerQ ε).1 ^ (d + 1) / (1 - (qWhittakerQ ε).1) =
      ((qWhittakerQ ε).1 / ((1 - (qWhittakerQ ε).1) / ε.1)) *
        Real.exp (-(ε.1 * d + Real.log ε.1)) := by
  simp only [qWhittakerQ, pow_succ, ← Real.exp_nat_mul, neg_add,
    Real.exp_add, Real.exp_neg (Real.log ε.1), Real.exp_log ε.2]
  field_simp [ε.2.ne', sub_ne_zero.mpr (qWhittakerQ ε).2.2.ne']

private theorem tendsto_qWhittaker_scaled_gap (d : PositiveTime → ℕ) (y : ℝ)
    (hy : Tendsto (fun ε => ε.1 * (d ε : ℝ) + Real.log ε.1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y)) :
    Tendsto (fun ε => (qWhittakerQ ε).1 ^ (d ε + 1) / (1 - (qWhittakerQ ε).1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (Real.exp (-y))) := by
  have hε : Tendsto (Subtype.val : PositiveTime → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun ε => (qWhittakerQ ε).1) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 1) := by
    simpa only [qWhittakerQ, neg_zero, Real.exp_zero] using hε.neg.rexp
  simpa only [qWhittaker_scaled_gap, Pi.div_apply, one_div_one, one_mul] using
    (hq.div tendsto_qWhittaker_mesh_ratio one_ne_zero).mul hy.neg.rexp

private theorem qWhittaker_interlacing_gaps (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (mu : QPartition N) (i : Fin (N + 1))
    (h₁ : mu.1 i ≤ lam.1 i.castSucc) (h₂ : lam.1 i.succ ≤ mu.1 i) :
    (ε.1 * (↑(lam.1 i.castSucc - mu.1 i) : ℝ) + Real.log ε.1 =
      qWhittakerRescale (N + 1) τ ε lam i.castSucc - qWhittakerRescale N τ ε mu i) ∧
    (ε.1 * (↑(mu.1 i - lam.1 i.succ) : ℝ) + Real.log ε.1 =
      qWhittakerRescale N τ ε mu i - qWhittakerRescale (N + 1) τ ε lam i.succ) := by
  simp only [qWhittakerRescale, Nat.cast_sub h₁, Nat.cast_sub h₂, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> ring

/-- The normalized row of branching coefficients in Borodin–Corwin
`PlambdaAeqn` and `Skewlemma` converges along interlacing partitions whose
centered rows converge. The limit is the exponential of the row energy. -/
theorem tendsto_qWhittaker_skew_row (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition (N + 1)) (mu : PositiveTime → QPartition N)
    (x : TodaState (N + 1)) (y : TodaState N)
    (hinterlaces : ∀ ε i, (mu ε).1 i ≤ (lam ε).1 i.castSucc ∧ (lam ε).1 i.succ ≤ (mu ε).1 i)
    (hx : Tendsto (fun ε => qWhittakerRescale (N + 1) τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x))
    (hy : Tendsto (fun ε => qWhittakerRescale N τ ε (mu ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 y)) :
    Tendsto (fun ε : PositiveTime =>
      let q := qWhittakerQ ε
      ∏ i : Fin (N + 1),
        qPochhammerInf q q.1 *
          qPochhammer q q.1 ((lam ε).1 i.castSucc - (lam ε).1 i.succ) /
          (qPochhammer q q.1 ((lam ε).1 i.castSucc - (mu ε).1 i) *
            qPochhammer q q.1 ((mu ε).1 i - (lam ε).1 i.succ)))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (↑(Real.exp (-(∑ i, (Real.exp (y i - x i.castSucc) +
          Real.exp (x i.succ - y i))))) : ℂ)) := by
  -- Coordinate differences give the exact centered lower gaps.
  have hg (ε : PositiveTime) (i : Fin (N + 1)) :=
    qWhittaker_interlacing_gaps N τ ε (lam ε) (mu ε) i
      (hinterlaces ε i).1 (hinterlaces ε i).2
  have H (i : Fin (N + 1)) := tendsto_qWhittaker_skew_factor
    (fun ε => (lam ε).1 i.castSucc - (mu ε).1 i)
    (fun ε => (mu ε).1 i - (lam ε).1 i.succ)
    (Real.exp (-(x i.castSucc - y i))) (Real.exp (-(y i - x i.succ)))
    (tendsto_qWhittaker_scaled_gap _ _ (((tendsto_pi_nhds.1 hx i.castSucc).sub
      (tendsto_pi_nhds.1 hy i)).congr fun ε => (hg ε i).1.symm))
    (tendsto_qWhittaker_scaled_gap _ _ (((tendsto_pi_nhds.1 hy i).sub
      (tendsto_pi_nhds.1 hx i.succ)).congr fun ε => (hg ε i).2.symm))
  -- Multiply the finitely many link limits and collect their exponents.
  have hp := tendsto_finsetProd Finset.univ (fun i _ => H i)
  simp only [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, neg_sub] at hp
  refine hp.congr fun ε => ?_
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  rw [Nat.sub_add_sub_cancel (hinterlaces ε i).1 (hinterlaces ε i).2]

/-- The bound in Borodin–Corwin `unifupperboundLemma` for one centered row
at mesh at most one. Each of its two interlacing gaps contributes
double-exponential decay, uniformly in the mesh and the entries. -/
theorem norm_qWhittaker_skew_row_le (N : ℕ) (τ ε : PositiveTime) (hε : ε.1 ≤ 1)
    (lam : QPartition (N + 1)) (mu : QPartition N)
    (hinterlaces : ∀ i, mu.1 i ≤ lam.1 i.castSucc ∧ lam.1 i.succ ≤ mu.1 i) :
    let q := qWhittakerQ ε
    let x := qWhittakerRescale (N + 1) τ ε lam
    let y := qWhittakerRescale N τ ε mu
    ‖∏ i : Fin (N + 1), qPochhammerInf q q.1 *
        qPochhammer q q.1 (lam.1 i.castSucc - lam.1 i.succ) /
        (qPochhammer q q.1 (lam.1 i.castSucc - mu.1 i) *
          qPochhammer q q.1 (mu.1 i - lam.1 i.succ))‖ ≤
      Real.exp (-(Real.exp (-1) / 2 *
        ∑ i, (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) := by
  let q := qWhittakerQ ε
  have hδ : 0 < 1 - q.1 := sub_pos.mpr q.2.2
  have hc : Real.exp (-1) ≤ q.1 / ((1 - q.1) / ε.1) := by
    have hq : q.1 = Real.exp (-ε.1) := rfl
    have hratio : (1 - q.1) / ε.1 ≤ 1 :=
      (div_le_one ε.2).mpr (by linarith only [Real.add_one_le_exp (-ε.1), hq])
    exact (Real.exp_le_exp.mpr (neg_le_neg hε)).trans
      (le_div_self q.2.1.le (div_pos hδ ε.2) hratio)
  -- Apply the one-link bound with the exact upper gap and the two centered gaps.
  dsimp only
  rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  obtain ⟨h₁, h₂⟩ := hinterlaces i
  rw [← Nat.sub_add_sub_cancel h₁ h₂]
  refine (norm_qWhittaker_skew_factor_le q _ _).trans (Real.exp_le_exp.mpr ?_)
  apply neg_le_neg
  rw [mul_comm (2 : ℝ) (1 - q.1), div_mul_eq_div_div, add_div]
  simp only [q, qWhittaker_scaled_gap]
  have hg := qWhittaker_interlacing_gaps N τ ε lam mu i h₁ h₂
  rw [hg.1, hg.2, neg_sub, neg_sub, ← mul_add, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem one_sub_finset_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : (∏ k ∈ s, f k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => (hf k).1) (fun k _ => (hf k).2)
    have hm := mul_le_of_le_one_left (sub_nonneg.mpr (hf i).2) hp
    nlinarith only [hm, ih]

private theorem qPochhammerInf_power_bounds (q : QParameter) (n : ℕ) :
    let a := q.1 ^ (n + 1)
    let r := (qPochhammerInf q ((q.1 : ℂ) ^ (n + 1))).re
    r ≤ 1 ∧ 1 - r ≤ a / (1 - q.1) := by
  let a := q.1 ^ (n + 1)
  let f : ℕ → ℝ := fun k => 1 - a * q.1 ^ k
  have ha : 0 ≤ a := pow_nonneg q.2.1.le _
  have ha₁ : a ≤ 1 := pow_le_one₀ q.2.1.le q.2.2.le
  have hf (k : ℕ) : f k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right ha (pow_le_one₀ q.2.1.le q.2.2.le)).trans ha₁),
      sub_le_self _ (mul_nonneg ha (pow_nonneg q.2.1.le _))⟩
  -- Take the real part of the convergent finite products.
  have hprod (m : ℕ) : qPochhammer q ((q.1 : ℂ) ^ (n + 1)) m =
      ((∏ k ∈ Finset.range m, f k : ℝ) : ℂ) := by
    simp only [f, a, qPochhammer, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
  have hlim : Tendsto (fun m => ∏ k ∈ Finset.range m, f k) atTop
      (𝓝 ((qPochhammerInf q ((q.1 : ℂ) ^ (n + 1))).re)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_qPochhammer q ((q.1 : ℂ) ^ (n + 1)))
    change Tendsto (fun m => (qPochhammer q ((q.1 : ℂ) ^ (n + 1)) m).re) atTop _ at h
    simpa only [hprod, Complex.ofReal_re] using h
  have hsum : HasSum (fun k : ℕ => a * q.1 ^ k) (a / (1 - q.1)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one q.2.1.le q.2.2).mul_left a
  refine ⟨le_of_tendsto hlim (Eventually.of_forall fun m =>
    Finset.prod_le_one₀ (fun k _ => (hf k).1) (fun k _ => (hf k).2)), ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim) hsum.tendsto_sum_nat
    (Eventually.of_forall fun m => ?_)
  simpa only [f, sub_sub_cancel] using one_sub_finset_prod_le_sum (Finset.range m) f hf

private theorem qWhittakerQ_pow_gap (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition N) (j : Fin N) :
    (qWhittakerQ ε).1 ^ (lam.1 j.castSucc - lam.1 j.succ + 1) =
      Real.exp (-ε.1) * (ε.1 ^ 2 * Real.exp
        (qWhittakerRescale N τ ε lam j.succ - qWhittakerRescale N τ ε lam j.castSucc)) := by
  have hmono : lam.1 j.succ ≤ lam.1 j.castSucc := lam.2 (by
    change j.val ≤ j.val + 1
    exact Nat.le_succ _)
  have hgap : qWhittakerRescale N τ ε lam j.succ - qWhittakerRescale N τ ε lam j.castSucc =
      ε.1 * ((lam.1 j.succ : ℝ) - lam.1 j.castSucc) - 2 * Real.log ε.1 := by
    simp only [qWhittakerRescale, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hlog : Real.exp (2 * Real.log ε.1) = ε.1 ^ 2 := by
    simpa only [Nat.cast_ofNat, Real.exp_log ε.2] using Real.exp_nat_mul (Real.log ε.1) 2
  rw [hgap, Real.exp_sub, hlog, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ ε.2.ne'),
    ← Real.exp_add]
  simp only [qWhittakerQ, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hmono]
  congr 1
  ring

/-- The product for the reciprocal squared torus norm in Borodin–Corwin
`Qlemma`, Step 1, is at most one. Its error from one is bounded by the
mesh times the sum of exponentials of adjacent centered coordinate differences. -/
theorem qWhittaker_inverse_norm_scaled_bounds (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    let d := (∏ j : Fin N, qPochhammerInf (qWhittakerQ ε)
      (((qWhittakerQ ε).1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1))).re
    d ∈ Ioc (0 : ℝ) 1 ∧
      1 - d ≤ ε.1 * ∑ j : Fin N, Real.exp
        (qWhittakerRescale N τ ε lam j.succ - qWhittakerRescale N τ ε lam j.castSucc) := by
  let q := qWhittakerQ ε
  let gap := fun j : Fin N => lam.1 j.castSucc - lam.1 j.succ
  choose d hd ed using fun j : Fin N => exists_pos_real_qPochhammerInf_power q (gap j)
  have hfactor (j : Fin N) := qPochhammerInf_power_bounds q (gap j)
  simp only [ed, Complex.ofReal_re] at hfactor
  have hε : 0 < 1 - Real.exp (-ε.1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ε.2))
  have hratio : (Real.exp (-ε.1) * ε.1 ^ 2) / (1 - Real.exp (-ε.1)) ≤ ε.1 := by
    apply (div_le_iff₀ hε).mpr
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε.1) (Real.exp_pos (-ε.1)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have hm' := mul_le_mul_of_nonneg_left hm ε.2.le
    nlinarith only [hm']
  -- Sum the individual geometric-series errors after changing to centered coordinates.
  let b := fun j : Fin N => Real.exp
    (qWhittakerRescale N τ ε lam j.succ - qWhittakerRescale N τ ε lam j.castSucc)
  have herr (j : Fin N) : 1 - d j ≤ ε.1 * b j := by
    refine (hfactor j).2.trans ?_
    change (qWhittakerQ ε).1 ^ (lam.1 j.castSucc - lam.1 j.succ + 1) /
      (1 - Real.exp (-ε.1)) ≤ ε.1 * b j
    rw [qWhittakerQ_pow_gap N τ ε lam j, ← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
  have hunit (j : Fin N) : d j ∈ Icc (0 : ℝ) 1 := ⟨(hd j).le, (hfactor j).1⟩
  change (∏ j : Fin N, qPochhammerInf q ((q.1 : ℂ) ^ (gap j + 1))).re ∈ Ioc (0 : ℝ) 1 ∧
    1 - (∏ j : Fin N, qPochhammerInf q ((q.1 : ℂ) ^ (gap j + 1))).re ≤ ε.1 * ∑ j, b j
  simp only [ed, ← Complex.ofReal_prod, Complex.ofReal_re]
  refine ⟨⟨Finset.prod_pos fun j _ => hd j,
    Finset.prod_le_one₀ (fun j _ => (hunit j).1) (fun j _ => (hunit j).2)⟩, ?_⟩
  rw [Finset.mul_sum]
  exact (one_sub_finset_prod_le_sum Finset.univ d hunit).trans
    (Finset.sum_le_sum fun j _ => herr j)

private theorem norm_sq_one_sub_mul (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - z * (r : ℂ)‖ ^ 2 = (1 - r) ^ 2 + r * ‖z - 1‖ ^ 2 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz, one_pow, Complex.normSq_apply] at h
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  linear_combination (r ^ 2 - r) * h

private theorem qPochhammer_torus_factor_le (ε : PositiveTime) (a : ℝ) (k : ℕ) :
    let q := qWhittakerQ ε
    let z := Complex.exp (Complex.I * ((ε.1 * a : ℝ) : ℂ))
    ‖1 - z * (q.1 : ℂ) ^ (k + 1)‖ ^ 2 ≤
      (1 - q.1 ^ (k + 1)) ^ 2 * (1 + (a / ((k : ℝ) + 1)) ^ 2) := by
  dsimp only
  let t := ε.1 * ((k : ℝ) + 1) / 2
  let r := (qWhittakerQ ε).1 ^ (k + 1)
  let z := Complex.exp (Complex.I * ((ε.1 * a : ℝ) : ℂ))
  have hr : r = Real.exp (-t) ^ 2 := by
    simp only [r, qWhittakerQ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    dsimp only [t]
    ring
  have hgap : 1 - r = Real.exp (-t) * (2 * Real.sinh t) := by
    rw [hr, Real.sinh_eq]
    have h := Real.exp_add (-t) t
    rw [neg_add_cancel, Real.exp_zero] at h
    linear_combination -h.symm
  have ht : 0 ≤ t := div_nonneg (mul_nonneg ε.2.le (by positivity)) (by norm_num)
  have hmul : Real.exp (-t) * (2 * t) ≤ 1 - r := by
    rw [hgap]
    gcongr
    exact Real.self_le_sinh_iff.mpr ht
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (-t) * (2 * t)) hmul 2
  rw [mul_pow, ← hr] at hp
  have hz : ‖z - 1‖ ≤ ε.1 * |a| := by
    simpa only [z, Real.norm_eq_abs, abs_mul, abs_of_pos ε.2] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ε.1 * a))
  have hsq : ‖z - 1‖ ^ 2 ≤ (2 * t) ^ 2 * (a / ((k : ℝ) + 1)) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq ?_
    rw [mul_pow, sq_abs]
    dsimp only [t]
    field_simp
  rw [← Complex.ofReal_pow]
  change ‖1 - z * (↑r : ℂ)‖ ^ 2 ≤ _
  rw [norm_sq_one_sub_mul z (Complex.norm_exp_I_mul_ofReal _) r]
  calc
    _ ≤ (1 - r) ^ 2 + r * ((2 * t) ^ 2 * (a / ((k : ℝ) + 1)) ^ 2) := by
      gcongr
      exact pow_nonneg (qWhittakerQ ε).2.1.le _
    _ ≤ (1 - r) ^ 2 + (1 - r) ^ 2 * (a / ((k : ℝ) + 1)) ^ 2 := by
      rw [← mul_assoc]
      gcongr
    _ = _ := by ring

private theorem tendsto_torus_factor_majorant (a : ℝ) :
    Tendsto (fun n : ℕ => a ^ 2 * ∏ k ∈ Finset.range n, (1 + (a / ((k : ℝ) + 1)) ^ 2))
      atTop (𝓝 (|a| * Real.sinh (Real.pi * |a|) / Real.pi)) := by
  let b := |a|
  have h (n : ℕ) :
      (∏ k ∈ Finset.range n, (1 - ((b : ℂ) * Complex.I) ^ 2 / ((k : ℂ) + 1) ^ 2)) =
        ((∏ k ∈ Finset.range n, (1 + (b / ((k : ℝ) + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp only [mul_pow, Complex.I_sq, mul_neg_one, neg_div, sub_neg_eq_add, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, div_pow]
  have hl := ((Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((b : ℂ) * Complex.I))).const_mul (b / Real.pi)
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.sin_mul_I, ← Complex.ofReal_sinh,
    Complex.mul_im] at hl
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    mul_one, zero_mul, add_zero] at hl
  convert hl using 1
  · ext n
    simp only [Function.comp_apply, h n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_zero, mul_one, sub_zero,
      add_zero]
    have hb : b ^ 2 = a ^ 2 := sq_abs a
    have hprod : (∏ k ∈ Finset.range n, (1 + (b / ((k : ℝ) + 1)) ^ 2)) =
        ∏ k ∈ Finset.range n, (1 + (a / ((k : ℝ) + 1)) ^ 2) := by
      simp only [div_pow, hb]
    rw [hprod, ← hb]
    field_simp [Real.pi_ne_zero]
    ring
  · congr 1
    dsimp only [b]
    ring

/-- The reciprocal q-Gamma growth estimate in Borodin–Corwin `Qlemma`, Step 4,
equation `365`, in product form. The mesh normalizes the torus factor,
including at spectral coincidences where its numerator vanishes. -/
theorem norm_qPochhammerInf_torus_le (ε : PositiveTime) (a : ℝ) :
    let q := qWhittakerQ ε
    let z := Complex.exp (Complex.I * ((ε.1 * a : ℝ) : ℂ))
    let d := qPochhammerInf q (q.1 : ℂ)
    d ≠ 0 ∧ ‖qPochhammerInf q z / ((ε.1 : ℂ) * d)‖ ≤
      Real.exp ((Real.pi + 1) * |a| / 2) := by
  dsimp only
  let q := qWhittakerQ ε
  let z := Complex.exp (Complex.I * ((ε.1 * a : ℝ) : ℂ))
  obtain ⟨d, hd, hD⟩ := exists_pos_real_qPochhammerInf_power q 0
  rw [Nat.zero_add, pow_one] at hD
  refine ⟨by rw [hD]; exact Complex.ofReal_ne_zero.mpr hd.ne', ?_⟩
  -- Factor out the zeroth term and compare the remaining finite products.
  have hfinite (n : ℕ) : ‖qPochhammer q z (n + 1)‖ ^ 2 ≤
      (ε.1 ^ 2 * ‖qPochhammer q (q.1 : ℂ) n‖ ^ 2) *
        (a ^ 2 * ∏ k ∈ Finset.range n, (1 + (a / ((k : ℝ) + 1)) ^ 2)) := by
    have hz : ‖1 - z‖ ^ 2 ≤ ε.1 ^ 2 * a ^ 2 := by
      rw [norm_sub_rev]
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ε.1 * a)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ε.2] at h
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
    have hprod := Finset.prod_le_prod₀
      (fun k (_ : k ∈ Finset.range n) => sq_nonneg ‖1 - z * (q.1 : ℂ) ^ (k + 1)‖)
      (fun k _ => qPochhammer_torus_factor_le ε a k)
    have hnormZ : ‖qPochhammer q z (n + 1)‖ ^ 2 =
        (∏ k ∈ Finset.range n, ‖1 - z * (q.1 : ℂ) ^ (k + 1)‖ ^ 2) * ‖1 - z‖ ^ 2 := by
      rw [qPochhammer, Finset.prod_range_succ', pow_zero, mul_one, Complex.norm_mul,
        mul_pow, norm_prod, Finset.prod_pow]
    have hnormQ : ‖qPochhammer q (q.1 : ℂ) n‖ ^ 2 =
        ∏ k ∈ Finset.range n, (1 - q.1 ^ (k + 1)) ^ 2 := by
      rw [qPochhammer, norm_prod, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro k _
      rw [← pow_succ', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnormZ, hnormQ]
    calc
      _ ≤ (∏ k ∈ Finset.range n, ((1 - q.1 ^ (k + 1)) ^ 2 *
            (1 + (a / ((k : ℝ) + 1)) ^ 2))) * (ε.1 ^ 2 * a ^ 2) := by
        exact mul_le_mul hprod hz (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  -- Euler's sine product controls the comparison uniformly in the mesh.
  have hnum := (((tendsto_qPochhammer q z).comp (tendsto_add_atTop_nat 1)).norm).pow 2
  have hden := ((tendsto_qPochhammer q (q.1 : ℂ)).norm.pow 2).const_mul (ε.1 ^ 2)
  have hlim := le_of_tendsto_of_tendsto hnum (hden.mul (tendsto_torus_factor_majorant a))
    (Eventually.of_forall hfinite)
  have hsquare : ‖qPochhammerInf q z / ((ε.1 : ℂ) * qPochhammerInf q (q.1 : ℂ))‖ ^ 2 ≤
      |a| * Real.sinh (Real.pi * |a|) / Real.pi := by
    rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm : 0 < ‖qPochhammerInf q (q.1 : ℂ)‖ := by
      rw [hD, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact hd
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos ε.2) (sq_pos_of_pos hnorm))).mpr
    simpa only [mul_comm (|a| * Real.sinh (Real.pi * |a|) / Real.pi)] using hlim
  have hsinh : Real.sinh (Real.pi * |a|) ≤ Real.exp (Real.pi * |a|) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (Real.pi * |a|), Real.exp_pos (-(Real.pi * |a|))]
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le
  refine hsquare.trans ?_
  calc
    _ ≤ |a| * Real.exp (Real.pi * |a|) :=
      (div_le_self (mul_nonneg (abs_nonneg _) (by positivity)) (by linarith [Real.pi_gt_three])).trans
        (mul_le_mul_of_nonneg_left hsinh (abs_nonneg _))
    _ ≤ Real.exp |a| * Real.exp (Real.pi * |a|) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |a|]) (Real.exp_pos _).le
    _ = Real.exp ((Real.pi + 1) * |a| / 2) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

private theorem norm_sklyaninDensity_le (N : ℕ) (ν : TodaState N) :
    ‖sklyaninDensity N ν‖ ≤
      ((2 * Real.pi) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹ *
        Real.exp (((Real.pi + 1) * (N + 1)) * ∑ j, |ν j|) := by
  let l : Filter PositiveTime := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hl : NeBot l := by
    dsimp only [l]
    rw [Filter.comap_neBot_iff_frequently]
    exact (eventually_mem_nhdsWithin.frequently).mono fun t ht => ⟨⟨t, ht⟩, rfl⟩
  -- The uniform growth estimate also holds for the pointwise limit.
  apply le_of_tendsto (tendsto_qTorus_sklyaninDensity N ν).norm
  filter_upwards [] with ε
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ (N + 1) *
      ((N + 1).factorial : ℝ))⁻¹), norm_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ j, ∏ k ∈ Finset.univ.erase j,
        Real.exp ((Real.pi + 1) * (|ν j| + |ν k|) / 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      intro j _
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro k _
      have h := (norm_qPochhammerInf_torus_le ε (-(ν j - ν k))).2
      rw [abs_neg] at h
      rw [show -(ε.1 : ℂ) * (Complex.I * ((ν j - ν k : ℝ) : ℂ)) =
        Complex.I * ((ε.1 * -(ν j - ν k) : ℝ) : ℂ) by push_cast; ring]
      exact h.trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub _ _)
          (by positivity)) (by norm_num)))
    _ ≤ ∏ j, ∏ k, Real.exp ((Real.pi + 1) * (|ν j| + |ν k|) / 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      exact fun j _ => Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset ..)
        (fun _ _ => Real.exp_nonneg _)
        (fun k _ _ => Real.one_le_exp_iff.mpr (by positivity))
    _ = _ := by
      simp_rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_nsmul, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      push_cast
      ring

/-- The Gaussian times linear-exponential majorant used in Borodin–Corwin
`Qlemma`, Step 4, is integrable in each spectral coordinate. -/
theorem integrable_qPlancherel_gaussian_linear (a b : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-(a * t^2) + b * |t|)) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(a * t^2) + b * |t|)) := by fun_prop
  refine ((integrable_exp_neg_mul_sq (div_pos ha two_pos)).const_mul
    (Real.exp (b ^ 2 / (2 * a)))).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hs : 0 ≤ (a * |t| - b)^2 := sq_nonneg _
  have hs' : 0 ≤ a^2 * t^2 - 2 * a * |t| * b + b^2 := by
    simpa only [sub_sq, mul_pow, sq_abs, mul_assoc, mul_left_comm, mul_comm] using hs
  have hb : b * |t| - a / 2 * t^2 ≤ b^2 / (2 * a) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hs'])
  linarith only [hb]

/-- The fixed-top-row integrability guard in Borodin–Corwin `Qlemma`, Step 4
and `thetaformula`. The Gaussian absorbs the Sklyanin growth, while the
modulus of the Givental integrand is the integrable zero-drift weight. -/
theorem integrable_whittakerEntranceIntegrand (N : ℕ) (τ : PositiveTime) (x : TodaState N) :
    Integrable (whittakerEntranceIntegrand N τ x) := by
  let b := (Real.pi + 1) * (N + 1 : ℝ)
  let c := ((2 * Real.pi) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹
  let w := fun u : TriangleCoordinates N => Real.exp (-whittakerEnergy N x u)
  have hw : Integrable w :=
    (Classical.choose_spec (existsUnique_whittaker_value N x).exists).1
  -- Completing the square bounds each one-dimensional exponential by a Gaussian.
  have hg := integrable_qPlancherel_gaussian_linear (τ.1 / 2) b (div_pos τ.2 two_pos)
  have hmajor := (Integrable.fintype_prod (ι := Fin (N + 1)) (fun _ => hg)).const_mul
    ((∫ u, w u) * c)
  have hF : StronglyMeasurable (fun p : TodaState N × TriangleCoordinates N =>
      whittakerFourierIntegrand N x p.1 p.2) :=
    ((continuous_whittakerFourierIntegrand N).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hS : Continuous (sklyaninDensity N) := by
    rw [show sklyaninDensity N = _ from funext (PathLaws.Whittaker.sklyanin_density_pair N)]
    unfold PathLaws.Whittaker.rho
    fun_prop
  have hmeas : StronglyMeasurable (whittakerEntranceIntegrand N τ x) :=
    (hF.integral_prod_right'.mul (by fun_prop)).mul hS.stronglyMeasurable
  -- Use the modulus bound before multiplying by the Gaussian and spectral factors.
  refine hmajor.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ν => ?_)
  have hW : ‖∫ u, whittakerFourierIntegrand N x ν u‖ ≤ ∫ u, w u :=
    norm_integral_le_of_norm_le hw
      (ae_of_all _ fun u => (norm_whittakerFourierIntegrand N x ν u).le)
  have hnonneg := (norm_nonneg _).trans hW
  simp only [whittakerEntranceIntegrand, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
  calc
    _ ≤ ((∫ u, w u) * Real.exp (-(τ.1 * ∑ j, ν j ^ 2) / 2)) *
        (c * Real.exp (b * ∑ j, |ν j|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le)
        (norm_sklyaninDensity_le N ν) (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = ((∫ u, w u) * c) *
        ∏ j, Real.exp (-(τ.1 / 2 * ν j ^ 2) + b * |ν j|)
      rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Real.exp_add]
      rw [show -(τ.1 * ∑ j, ν j ^ 2) / 2 = -(τ.1 / 2 * ∑ j, ν j ^ 2) by ring]
      ring

/-- BCF `Neilpolyproof`, Step 1, and `problemma2`: use the uniform q-exponential estimate and
weak convergence to pass to the Laplace test on the reflected last coordinate.
This assumes `q_whittaker_limit` from
task KM-PROVE-GT-Q-WHITTAKER-LIMIT. -/
theorem tendsto_q_whittaker_laplace_of_weak_limit (N : ℕ) (τ u : PositiveTime)
    (h_q_whittaker_limit : ∀ (N : ℕ) (τ : PositiveTime),
      ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
        let ρ := whittakerEntranceDensity N τ h
        let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
        Integrable ρ ∧ IsProbabilityMeasure μ ∧
        ∀ f : BoundedContinuousFunction (TodaState N) ℝ,
          (∀ ε : PositiveTime, Integrable (fun lam => f (qWhittakerRescale N τ ε lam))
            (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
          Integrable f μ ∧
          Tendsto (fun ε : PositiveTime => ∫ lam, f (qWhittakerRescale N τ ε lam)
            ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)))
            (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ))) :
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      let f := fun x : TodaState N => Real.exp (-u.1 * Real.exp (-x (Fin.last N)))
      let ζ := fun ε : PositiveTime =>
        (⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
          (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩ : Iio (0 : ℝ))
      (∀ ε, Integrable (qLaplaceTest N (qWhittakerQ ε) (ζ ε))
        (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
      Integrable f μ ∧
      Tendsto (fun ε : PositiveTime => ∫ lam, qLaplaceTest N (qWhittakerQ ε) (ζ ε) lam
        ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ)) := by
  -- Use the same entrance witness and limiting law as the weak convergence theorem.
  obtain ⟨h, -, -, hweak⟩ := h_q_whittaker_limit N τ
  refine ⟨h, ?_⟩
  dsimp only
  let μ := (volume : Measure (TodaState N)).withDensity
    (fun x => ENNReal.ofReal (whittakerEntranceDensity N τ h x))
  -- The reflected last-coordinate test is continuous and takes values in the unit interval.
  let f₀ := fun x : TodaState N => Real.exp (-u.1 * Real.exp (-x (Fin.last N)))
  have hunit (x : TodaState N) : f₀ x ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.2.le) (Real.exp_pos _).le)⟩
  let f := BoundedContinuousFunction.mkOfBound (⟨f₀, by dsimp only [f₀]; fun_prop⟩) 1
    (fun x y => by
      change dist (f₀ x) (f₀ y) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hunit x).1, (hunit y).2], by linarith [(hunit x).2, (hunit y).1]⟩)
  let ζ := fun ε : PositiveTime =>
    (⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
      (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩ : Iio (0 : ℝ))
  let law := fun ε : PositiveTime => qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)
  let Q := fun ε : PositiveTime => ∫ lam, qLaplaceTest N (qWhittakerQ ε) (ζ ε) lam ∂(law ε)
  let F := fun ε : PositiveTime => ∫ lam, f₀ (qWhittakerRescale N τ ε lam) ∂(law ε)
  let l := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  -- Normalization transfers the uniform error on partitions to their expectations.
  have (ε : PositiveTime) : IsProbabilityMeasure (law ε) :=
    (q_whittaker_plancherel_probability N (qWhittakerQ ε) (qWhittakerGamma τ ε)).2
  have hε : Tendsto (Subtype.val : PositiveTime → ℝ) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hdiff : Tendsto (fun ε => Q ε - F ε) l (𝓝 0) := by
    apply (tendsto_iff_dist_tendsto_zero).mpr
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero (g := fun ε : PositiveTime => 16 * ε.1)
      (fun _ => abs_nonneg _) (fun ε => ?_) ?_
    · exact (qLaplaceTest_scaled_integral_bounds N τ ε u).2.2
    · simpa only [mul_zero] using hε.const_mul 16
  refine ⟨fun ε => (qLaplaceTest_scaled_integral_bounds N τ ε u).1, (hweak f).2.1, ?_⟩
  -- Apply weak convergence to the limiting test and add the vanishing error.
  have hF : Tendsto F l (𝓝 (∫ x, f₀ x ∂μ)) := (hweak f).2.2
  simpa only [sub_add_cancel, zero_add] using hdiff.add hF

end
end KPZErgodicity.GridTail
