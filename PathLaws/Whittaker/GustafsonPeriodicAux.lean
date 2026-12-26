module

public import PathLaws.Whittaker.GustafsonShift
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Complex Filter MeasureTheory Set
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker.GustafsonPeriodicAux

noncomputable section

private lemma pow_le_exp (m : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (1 + t)^m ≤ ((m.factorial : ℝ) / δ^m * Real.exp δ) * Real.exp (δ * t) := by
  have h := Real.pow_div_factorial_le_exp (x := δ * (1 + t)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_comm ((1 + t)^m)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private lemma abs_add_pow (x y : ℝ) (m : ℕ) :
    (1 + |x + y|)^m ≤ (1 + |x|)^m * (1 + |y|)^m := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := abs_add_le x y
  nlinarith only [h, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- Translating a strip bound by a fixed complex parameter preserves its exponential
rate and polynomial degree, as used in Astra (8) for the periodic quotient. -/
theorem translated_bound (f : ℂ → ℂ) (a : ℂ) (c C d K : ℝ) (m : ℕ)
    (hK : 0 ≤ K)
    (hf : ∀ z : ℂ, c + a.re ≤ z.re → z.re ≤ C + a.re →
      ‖f z‖ ≤ K * (1 + |z.im|)^m * Real.exp (d * |z.im|)) :
    ∃ L > 0, ∀ z : ℂ, c ≤ z.re → z.re ≤ C →
      ‖f (z + a)‖ ≤ L * (1 + |z.im|)^m * Real.exp (d * |z.im|) := by
  refine ⟨(K + 1) * (1 + |a.im|)^m * Real.exp (|d| * |a.im|), by positivity, ?_⟩
  intro z hz hZ
  have he : d * |z.im + a.im| ≤ d * |z.im| + |d| * |a.im| := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    calc
      _ ≤ |d * (|z.im + a.im| - |z.im|)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using abs_abs_sub_abs_le_abs_sub (z.im + a.im) z.im) (abs_nonneg _)
  calc
    _ ≤ K * (1 + |z.im + a.im|)^m * Real.exp (d * |z.im + a.im|) :=
      hf _ (by simpa only [add_re] using add_le_add_left hz _) (by simpa only [add_re] using add_le_add_left hZ _)
    _ ≤ (K + 1) * ((1 + |z.im|)^m * (1 + |a.im|)^m) *
        Real.exp (d * |z.im| + |d| * |a.im|) := by
      gcongr
      · linarith
      · exact abs_add_pow _ _ _
    _ = _ := by rw [Real.exp_add]; ring

private lemma distance_bound {N : ℕ} (w : TodaState N) :
    (∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |w k - w j|) ≤ N * ∑ j, |w j| := by
  classical
  calc
    _ ≤ ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), (|w j| + |w k|) := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (abs_sub _ _).trans_eq (add_comm _ _)
    _ = ∑ j, ∑ k, ((if j < k then |w j| else 0) + (if k < j then |w j| else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      rw [show (∑ j, ∑ k, if j < k then |w k| else 0) =
          ∑ j, ∑ k, if k < j then |w j| else 0 from Finset.sum_comm]
    _ = ∑ j, ∑ k ∈ Finset.univ.erase j, |w j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.filter_ne']
      -- Count each other coordinate once, irrespective of its order.
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_trichotomy j k with h | rfl | h
      · simp [h, h.asymm, h.ne']
      · simp
      · simp [h, h.asymm, h.ne]
    _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul, Finset.mul_sum]

private def weight (N : ℕ) (w : TodaState N) : ℝ :=
  (ENNReal.ofReal (sklyaninDensity N w).re).toReal

private lemma weight_continuous (N : ℕ) : Continuous (weight N) := by
  unfold weight
  simp only [sklyanin_density_pair, ofReal_re, ENNReal.toReal_ofReal', rho]
  fun_prop

private lemma weight_bound (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > 0, ∀ w : TodaState N, ‖weight N w‖ ≤
      D * Real.exp ((Real.pi + δ) * N * ∑ i, |w i|) := by
  obtain ⟨C, _, hC⟩ := GustafsonShiftAux.pair_bounds hδ
  let K : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  let D := (max 1 C ^ (N + 1))^(N + 1)
  refine ⟨D / K, by dsimp [D, K]; positivity, ?_⟩
  intro w
  -- Pair the reciprocal Gamma factors, keeping the exact exponential rate of each pair.
  have hp (i j : Fin (N + 1)) :
      ‖(w j - w i) * Real.sinh (Real.pi * (w j - w i)) / Real.pi‖ ≤
        max 1 C * Real.exp ((Real.pi + δ) * |w j - w i|) := by
    let t := w j - w i
    have he : GustafsonShiftAux.pairFactor ((t : ℂ) * I) =
        ((t * Real.sinh (Real.pi * t) / Real.pi : ℝ) : ℂ) := by
      unfold GustafsonShiftAux.pairFactor GustafsonShiftAux.sineFactor
      push_cast
      rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      calc
        _ = -((t : ℂ) * (Real.sinh (Real.pi * t) : ℂ)) * (I * I) / (Real.pi : ℂ) := by ring
        _ = _ := by rw [I_mul_I]; ring
    rw [← norm_real, ← he]
    exact ((hC ((t : ℂ) * I) (by simp [mul_re])).1).trans (by
      simp only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero, add_zero, t]
      gcongr
      exact le_max_right _ _)
  -- Each coordinate contributes to at most N distances in the triangular product.
  have hρ : ‖rho w‖ ≤ D * Real.exp ((Real.pi + δ) * N * ∑ i, |w i|) := by
    calc
      _ ≤ ∏ j, ∏ k ∈ Finset.univ.filter (j < ·),
          (max 1 C * Real.exp ((Real.pi + δ) * |w k - w j|)) := by
        simp only [rho, norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hp j k
      _ ≤ ∏ j : Fin (N + 1), max 1 C ^ (N + 1) *
          ∏ k ∈ Finset.univ.filter (j < ·), Real.exp ((Real.pi + δ) * |w k - w j|) := by
        simp only [Finset.prod_mul_distrib]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simp only [Finset.prod_const]
        rw [← Finset.prod_const (s := (Finset.univ : Finset (Fin (N + 1)))) (max 1 C ^ (N + 1))]
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro j _
        apply pow_le_pow_right₀ (le_max_left _ _)
        exact (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (N + 1)))) (j < ·)).trans_eq (by simp : (Finset.univ : Finset (Fin (N + 1))).card = N + 1)
      _ ≤ _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, ← Finset.mul_sum, D]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (distance_bound w) (by positivity)
  simp only [weight, sklyanin_density_pair, ofReal_re, ENNReal.toReal_ofReal', Real.norm_eq_abs]
  change |max (rho w / K) 0| ≤ _
  have hK : 0 < K := by dsimp [K]; positivity
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  calc
    rho w / K ≤ ‖rho w‖ / K := by rw [Real.norm_eq_abs]; exact div_le_div_of_nonneg_right (le_abs_self _) hK.le
    _ ≤ _ := (div_le_div_of_nonneg_right hρ hK.le).trans_eq (by ring)

private def fixedPart {N : ℕ} (A B : Fin (N + 2) → ℂ) (w : TodaState N) : ℂ :=
  (weight N w : ℂ) * ∏ i, (GustafsonShiftAux.gammaRow (fun j : Fin (N + 1) => A j.succ)
    (fun j : Fin (N + 1) => B j.succ) (I * w i) * Gamma (B 0 - I * w i))

private lemma fixedPart_continuous {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) :
    Continuous (fixedPart A B) := by
  unfold fixedPart GustafsonShiftAux.gammaRow
  have hΓ (a : ℂ) (ha : 0 < a.re) (i : Fin (N + 1)) (s : ℝ) :
      Continuous (fun w : TodaState N => Gamma (a + I * (s * w i : ℝ))) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (continuousAt_Gamma _ fun m he => by
      have hre := congrArg Complex.re he
      simp [add_re, mul_re] at hre
      linarith only [hre, ha, Nat.cast_nonneg (α := ℝ) m]).comp (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply i))))).continuousAt
  have h₁ (i : Fin (N + 1)) (j : Fin (N + 1)) :
      Continuous (fun w : TodaState N => Gamma (A j.succ + I * w i)) := by simpa using hΓ _ (hA j.succ) i 1
  have h₂ (i : Fin (N + 1)) (j : Fin (N + 2)) :
      Continuous (fun w : TodaState N => Gamma (B j - I * w i)) := by
    simpa [sub_eq_add_neg, mul_neg] using hΓ _ (hB j) i (-1)
  exact (Complex.continuous_ofReal.comp (weight_continuous N)).mul <|
    continuous_finsetProd _ fun i _ =>
      ((continuous_finsetProd _ fun j _ => h₁ i j).mul
        (continuous_finsetProd _ fun j _ => h₂ i j.succ)).mul (h₂ i 0)

private lemma fixedPart_bound {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) :
    ∃ K > 0, ∀ w : TodaState N, ‖fixedPart A B w‖ ≤
      K * Real.exp ((-5 * Real.pi / 4) * ∑ i, |w i|) := by
  let δ := Real.pi / (16 * ((N : ℝ) + 2))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdπ : δ ≤ Real.pi / 2 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
  obtain ⟨D, hD, hbD⟩ := weight_bound N hd
  obtain ⟨C, hC, hbC⟩ := GustafsonShiftAux.gammaRow_bound
    (fun j : Fin (N + 1) => A j.succ) (fun j : Fin (N + 1) => B j.succ) 0 0 δ
    (by simpa using fun j : Fin (N + 1) => hA j.succ)
    (by simpa using fun j : Fin (N + 1) => hB j.succ) hd hdπ
  obtain ⟨E, m, hE, hbE⟩ := gamma_strip (B 0).re (B 0).re (hB 0) 0
  simp only [iteratedDeriv_zero] at hbE
  obtain ⟨L, hL, hbL⟩ := translated_bound Gamma (B 0) 0 0 (-Real.pi / 2) E m hE.le
    (by simpa [neg_mul, div_mul_eq_mul_div] using hbE)
  let R := L * ((m.factorial : ℝ) / δ^m * Real.exp δ)
  let g := (2 * ((N : ℝ) + 1) + 1) * (-Real.pi / 2 + δ)
  refine ⟨D * (C * R)^(N + 1), by dsimp [R]; positivity, fun w => ?_⟩
  have hr (i : Fin (N + 1)) : ‖Gamma (B 0 - I * w i)‖ ≤ R * Real.exp ((-Real.pi / 2 + δ) * |w i|) := by
    have h := hbL (-I * w i) (by simp [mul_re]) (by simp [mul_re])
    rw [show -I * (w i : ℂ) + B 0 = B 0 - I * w i by ring] at h
    simp only [mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, neg_zero,
      zero_mul, neg_one_mul, zero_add, abs_neg] at h
    refine h.trans ?_
    calc
      _ ≤ L * (((m.factorial : ℝ) / δ^m * Real.exp δ) * Real.exp (δ * |w i|)) *
          Real.exp (-Real.pi / 2 * |w i|) := by gcongr; exact pow_le_exp m hd (abs_nonneg _)
      _ = _ := by rw [add_mul, Real.exp_add]; dsimp [R]; ring
  have hrow (i : Fin (N + 1)) :
      ‖GustafsonShiftAux.gammaRow (fun j : Fin (N + 1) => A j.succ)
        (fun j : Fin (N + 1) => B j.succ) (I * w i) * Gamma (B 0 - I * w i)‖ ≤
      (C * R) * Real.exp (g * |w i|) := by
    have h := hbC (I * w i) (by simp [mul_re]) (by simp [mul_re])
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
      Nat.cast_add, Nat.cast_one] at h
    rw [norm_mul]
    refine (mul_le_mul h (hr i) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show g * |w i| = (2 * ((N : ℝ) + 1) * (-Real.pi / 2 + δ)) * |w i| +
        (-Real.pi / 2 + δ) * |w i| by dsimp [g]; ring, Real.exp_add]
    ring
  have hprod := GustafsonShiftAux.gamma_rows_product_bound w _ (fun _ => C * R) g hrow
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  simp only [fixedPart, norm_mul, norm_real]
  refine (mul_le_mul (hbD w) hprod (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul]
  gcongr
  have he : (Real.pi + δ) * N + g ≤ -21 * Real.pi / 16 := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    dsimp [g, δ]
    field_simp
    nlinarith only [Real.pi_pos]
  linarith only [he, Real.pi_pos]

private def varyingPart {N : ℕ} (G : ℂ → ℂ) (z : ℂ) (w : TodaState N) : ℂ :=
  ∏ i, G (z + I * w i)

private lemma varying_factor_bounds (c C : ℝ) (hc : 0 < c) :
    ∃ L > 0, ∃ m : ℕ, ∀ z : ℂ, c ≤ z.re → z.re ≤ C → ∀ t : ℝ,
      let b := L * (1 + |z.im|)^m * Real.exp (-Real.pi / 2 * |z.im|) *
        Real.exp ((5 * Real.pi / 8) * |t|)
      ‖Gamma (z + I * t)‖ ≤ b ∧ ‖deriv Gamma (z + I * t)‖ ≤ b := by
  obtain ⟨D, a, hD, h₀⟩ := gamma_strip c C hc 0
  obtain ⟨E, b, hE, h₁⟩ := gamma_strip c C hc 1
  simp only [iteratedDeriv_zero] at h₀
  simp only [iteratedDeriv_one] at h₁
  let m := max a b
  let δ := Real.pi / 8
  have hd : 0 < δ := by dsimp [δ]; positivity
  refine ⟨(D + E) * ((m.factorial : ℝ) / δ^m * Real.exp δ), by positivity, m,
    fun z hz hZ t => ?_⟩
  have hre : (z + I * t).re = z.re := by simp [mul_re]
  have him : (z + I * t).im = z.im + t := by simp [mul_im]
  -- The triangle inequality keeps the full decay in the moving parameter.
  -- Only the polynomial in the integration coordinate is absorbed into an exponential.
  have hroot (Q : ℝ) (k : ℕ) (hQ : 0 < Q) (hQE : Q ≤ D + E) (hk : k ≤ m) :
      Q * (1 + |z.im + t|)^k * Real.exp (-Real.pi * |z.im + t| / 2) ≤
        (D + E) * ((m.factorial : ℝ) / δ^m * Real.exp δ) *
          (1 + |z.im|)^m * Real.exp (-Real.pi / 2 * |z.im|) *
            Real.exp ((5 * Real.pi / 8) * |t|) := by
    have htri : |z.im| ≤ |z.im + t| + |t| := by
      simpa using abs_sub (z.im + t) t
    have he : -Real.pi * |z.im + t| / 2 ≤ -Real.pi / 2 * |z.im| + Real.pi / 2 * |t| := by
      nlinarith only [mul_le_mul_of_nonneg_left htri Real.pi_pos.le]
    calc
      _ ≤ (D + E) * ((1 + |z.im|)^m * (1 + |t|)^m) *
          Real.exp (-Real.pi / 2 * |z.im| + Real.pi / 2 * |t|) := by
        gcongr
        exact (pow_le_pow_right₀ (by linarith [abs_nonneg (z.im + t)]) hk).trans (abs_add_pow _ _ _)
      _ ≤ (D + E) * ((1 + |z.im|)^m *
          (((m.factorial : ℝ) / δ^m * Real.exp δ) * Real.exp (δ * |t|))) *
          Real.exp (-Real.pi / 2 * |z.im| + Real.pi / 2 * |t|) := by
        gcongr
        exact pow_le_exp m hd (abs_nonneg _)
      _ = _ := by
        rw [show 5 * Real.pi / 8 * |t| = δ * |t| + Real.pi / 2 * |t| by dsimp [δ]; ring]
        simp only [Real.exp_add]
        ring
  refine ⟨?_, ?_⟩
  · exact (h₀ _ (hre ▸ hz) (hre ▸ hZ)).trans (by rw [him]; exact hroot D a hD (by linarith) (le_max_left _ _))
  · exact (h₁ _ (hre ▸ hz) (hre ▸ hZ)).trans (by rw [him]; exact hroot E b hE (by linarith) (le_max_right _ _))

private def kernel {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ) (w : TodaState N) : ℂ :=
  fixedPart A B w * varyingPart Gamma z w

private def kernelDeriv {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ) (w : TodaState N) : ℂ :=
  fixedPart A B w * ∑ i : Fin (N + 1), ∏ j, if j = i then deriv Gamma (z + I * w j)
    else Gamma (z + I * w j)

private lemma kernel_eq {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ) (w : TodaState N) :
    kernel A B z w = weight N w • gustafsonNumerator (Function.update A 0 z) B w := by
  simp only [kernel, fixedPart, varyingPart, Complex.real_smul, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [GustafsonShiftAux.gammaRow, Fin.prod_univ_succ,
    Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
  ring

private lemma transfer_integral {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ)
    (h : Integrable (gustafsonNumerator (Function.update A 0 z) B) (sklyaninMeasure N)) :
    Integrable (kernel A B z) ∧
    (∫ w, gustafsonNumerator (Function.update A 0 z) B w ∂sklyaninMeasure N) =
      ∫ w, kernel A B z w := by
  have hm : Measurable fun w : TodaState N => ENNReal.ofReal (sklyaninDensity N w).re := by
    simp only [sklyanin_density_pair, ofReal_re, rho]
    fun_prop
  have hfin := ae_of_all (volume : Measure (TodaState N))
    (fun w => ENNReal.ofReal_lt_top (r := (sklyaninDensity N w).re))
  -- The same finite density transfers absolute convergence and the integral.
  unfold sklyaninMeasure at h ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm hfin] at h
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  rw [show kernel A B z = _ from funext (kernel_eq A B z)]
  exact ⟨h, rfl⟩

private lemma update_pos {N : ℕ} {A : Fin (N + 2) → ℂ} (hA : ∀ r, 0 < (A r).re)
    {z : ℂ} (hz : 0 < z.re) : ∀ r, 0 < (Function.update A 0 z r).re := by
  intro r
  by_cases hr : r = 0
  · subst r
    simpa using hz
  · simpa only [Function.update_of_ne hr] using hA r

private lemma kernel_bounds {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (c C : ℝ) (hc : 0 < c) :
    ∃ D > 0, ∃ M : ℕ, ∀ z : ℂ, c ≤ z.re → z.re ≤ C → ∀ w : TodaState N,
      let b := D * ((1 + |z.im|)^M * Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |z.im|)) *
        Real.exp (- (5 * Real.pi / 8) * ∑ i, |w i|)
      ‖kernel A B z w‖ ≤ b ∧ ‖kernelDeriv A B z w‖ ≤ (N + 1 : ℕ) * b := by
  obtain ⟨D, hD, hf⟩ := fixedPart_bound A B hA hB
  obtain ⟨L, hL, m, hv⟩ := varying_factor_bounds c C hc
  refine ⟨D * L^(N + 1), by positivity, m * (N + 1), ?_⟩
  intro z hz hZ w
  let q := L * (1 + |z.im|)^m * Real.exp (-Real.pi / 2 * |z.im|)
  have hprod (f : Fin (N + 1) → ℂ) (h : ∀ j, ‖f j‖ ≤ q * Real.exp (5 * Real.pi / 8 * |w j|)) :
      ‖fixedPart A B w * ∏ j, f j‖ ≤
        D * L^(N + 1) * ((1 + |z.im|)^(m * (N + 1)) *
          Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |z.im|)) *
            Real.exp (-(5 * Real.pi / 8) * ∑ i, |w i|) := by
    have hp := GustafsonShiftAux.gamma_rows_product_bound w f (fun _ => q) _ h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    rw [norm_mul]
    refine (mul_le_mul (hf w) hp (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [q, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    rw [show (N + 1 : ℕ) * (-Real.pi / 2 * |z.im|) =
        -Real.pi / 2 * (N + 1 : ℕ) * |z.im| by ring,
      show -(5 * Real.pi / 8) * ∑ i, |w i| =
        (-5 * Real.pi / 4) * (∑ i, |w i|) + (5 * Real.pi / 8) * (∑ i, |w i|) by ring,
      Real.exp_add]
    ring
  refine ⟨hprod _ (fun j => (hv z hz hZ (w j)).1), ?_⟩
  dsimp only [kernelDeriv]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (N + 1), _ := by
      apply Finset.sum_le_sum
      intro i _
      apply hprod
      intro j
      split_ifs
      · exact (hv z hz hZ (w j)).2
      · exact (hv z hz hZ (w j)).1
    _ = _ := by simp [nsmul_eq_mul]

private lemma gamma_differentiableAt {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z fun m h => by
    have he := congrArg Complex.re h
    simp only [neg_re, natCast_re] at he
    linarith only [he, hz, Nat.cast_nonneg (α := ℝ) m]

private lemma kernel_hasDerivAt {N : ℕ} (A B : Fin (N + 2) → ℂ) (z : ℂ)
    (hz : 0 < z.re) (w : TodaState N) :
    HasDerivAt (fun z => kernel A B z w) (kernelDeriv A B z w) z := by
  have hi (j : Fin (N + 1)) :
      HasDerivAt (fun z => Gamma (z + I * w j)) (deriv Gamma (z + I * w j)) z := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      (gamma_differentiableAt (z := z + I * w j) (by simpa [mul_re] using hz)).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (I * w j))
  apply HasDerivAt.const_mul
  unfold varyingPart
  convert HasDerivAt.fun_finsetProd (fun j (_ : j ∈ Finset.univ) => hi j) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), smul_eq_mul, mul_comm]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))

private lemma kernel_continuous {N : ℕ} (A B : Fin (N + 2) → ℂ) (hA : ∀ r, 0 < (A r).re)
    (hB : ∀ r, 0 < (B r).re) (z : ℂ) (hz : 0 < z.re) : Continuous (kernel A B z) := by
  apply (fixedPart_continuous A B hA hB).mul
  apply continuous_finsetProd
  intro i _
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc : Continuous (fun v : TodaState N => z + I * v i) :=
    continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply i)))
  exact ContinuousAt.comp (f := fun v : TodaState N => z + I * v i)
    (gamma_differentiableAt (z := z + I * w i) (by simpa [mul_re] using hz)).continuousAt hc.continuousAt

private lemma kernelDeriv_continuous {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (z : ℂ) (hz : 0 < z.re) :
    Continuous (kernelDeriv A B z) := by
  have hp : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const continuous_re
  have hΓ : DifferentiableOn ℂ Gamma {v : ℂ | 0 < v.re} :=
    fun _ hv => (gamma_differentiableAt hv).differentiableWithinAt
  refine (fixedPart_continuous A B hA hB).mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetProd _ fun j _ => ?_)
  have hc : Continuous (fun w : TodaState N => z + I * w j) :=
    continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply j)))
  have hm (w : TodaState N) : z + I * w j ∈ {v : ℂ | 0 < v.re} := by
    simpa [mul_re] using hz
  by_cases hj : j = i
  · simp only [hj, ite_true] at ⊢
    subst j
    exact (hΓ.deriv hp).continuousOn.comp_continuous hc hm
  · simp only [hj, ite_false]
    exact hΓ.continuousOn.comp_continuous hc hm

/-- The fixed-contour integral in Astra's proof of Kozlowski's `ecriture integrale Gustafsen`
is holomorphic in the first parameter. The paired density and the strip estimates (8)
dominate the differentiated products on a neighborhood of each point. -/
theorem integral_differentiableAt {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (z : ℂ) (hz : 0 < z.re) :
    Integrable (gustafsonNumerator (Function.update A 0 z) B) (sklyaninMeasure N) ∧
    DifferentiableAt ℂ
      (fun z => ∫ w, gustafsonNumerator (Function.update A 0 z) B w ∂sklyaninMeasure N) z := by
  let s := {u : ℂ | z.re / 2 < u.re ∧ u.re < z.re + 1 ∧ |u.im| < |z.im| + 1}
  have hsOpen : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))
  have hzs : z ∈ s := ⟨by linarith, by linarith, by linarith⟩
  have hs : ∀ᶠ u in 𝓝 z, u ∈ s := hsOpen.mem_nhds hzs
  have hpos (u : ℂ) (hu : u ∈ s) : 0 < u.re := (half_pos hz).trans hu.1
  obtain ⟨D, hD, M, hb⟩ := kernel_bounds A B hA hB (z.re / 2) (z.re + 1) (half_pos hz)
  let L := (N + 1 : ℕ) * D * (1 + (|z.im| + 1))^M
  let b := fun w : TodaState N => L * Real.exp (-(5 * Real.pi / 8) * ∑ i, |w i|)
  have hbInt : Integrable b := GustafsonShiftAux.integrable_exp_sum _ (by positivity)
  have hbound (u : ℂ) (hu : u ∈ s) (w : TodaState N) : ‖kernelDeriv A B u w‖ ≤ b w := by
    refine (hb u hu.1.le hu.2.1.le w).2.trans ?_
    have he : Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |u.im|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (show -Real.pi / 2 * (N + 1 : ℕ) * |u.im| ≤ 0 by
        rw [neg_div, neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
    dsimp [b, L]
    calc
      _ ≤ (N + 1 : ℕ) * (D * ((1 + (|z.im| + 1))^M * 1) *
            Real.exp (-(5 * Real.pi / 8) * ∑ i, |w i|)) := by gcongr; exact hu.2.2.le
      _ = _ := by ring
  have hmeas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable (kernel A B u) :=
    hs.mono fun u hu => (kernel_continuous A B hA hB u (hpos u hu)).aestronglyMeasurable
  have hInt := (gustafson_shift N _ B (update_pos hA hz) hB).1
  refine ⟨hInt, ?_⟩
  have hmeas' := (kernelDeriv_continuous A B hA hB z hz).aestronglyMeasurable (μ := volume)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    (transfer_integral A B z hInt).1 hmeas'
    (ae_of_all _ fun w u hu => hbound u hu w) hbInt
    (ae_of_all _ fun w u hu => kernel_hasDerivAt A B u (hpos u hu) w)).2
  apply hder.differentiableAt.congr_of_eventuallyEq
  exact hs.mono fun u hu => (transfer_integral A B u
    (gustafson_shift N _ B (update_pos hA (hpos u hu)) hB).1).2

/-- The numerator of the quotient in Astra's periodicity argument for Kozlowski's
`ecriture integrale Gustafsen` has polynomial loss and exact exponential decay
on a vertical strip. The integral is absolutely convergent throughout the strip. -/
theorem integral_strip_bound {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (c C : ℝ) (hc : 0 < c) :
    ∃ D > 0, ∃ M : ℕ, ∀ z : ℂ, c ≤ z.re → z.re ≤ C →
      Integrable (gustafsonNumerator (Function.update A 0 z) B) (sklyaninMeasure N) ∧
      ‖∫ w, gustafsonNumerator (Function.update A 0 z) B w ∂sklyaninMeasure N‖ ≤
        D * (1 + |z.im|)^M * Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |z.im|) := by
  obtain ⟨D, hD, M, hb⟩ := kernel_bounds A B hA hB c C hc
  let b := fun w : TodaState N => Real.exp (-(5 * Real.pi / 8) * ∑ i, |w i|)
  have hi : Integrable b := by
    simpa only [one_mul] using GustafsonShiftAux.integrable_exp_sum (n := N + 1) 1
      (show 0 < 5 * Real.pi / 8 by positivity)
  let K := ∫ w, b w
  have hK : 0 ≤ K := integral_nonneg (fun _ => Real.exp_nonneg _)
  refine ⟨D * (K + 1), by positivity, M, fun z hz hZ => ?_⟩
  have hInt := (gustafson_shift N _ B (update_pos hA (hc.trans_le hz)) hB).1
  refine ⟨hInt, ?_⟩
  rw [(transfer_integral A B z hInt).2]
  calc
    _ ≤ ∫ w : TodaState N, (D * ((1 + |z.im|)^M *
        Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |z.im|))) * b w :=
      norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun w => (hb z hz hZ w).1)
    _ ≤ _ := by
      rw [integral_const_mul]
      change _ * K ≤ _
      have hprod : D * K ≤ D * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hD.le
      calc
        _ = D * K * ((1 + |z.im|)^M * Real.exp (-Real.pi / 2 * (N + 1 : ℕ) * |z.im|)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (by ring)

end

end PathLaws.Whittaker.GustafsonPeriodicAux
