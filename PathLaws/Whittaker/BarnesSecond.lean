module

public import PathLaws.Whittaker.Defs
import PathLaws.Analysis.ExpIntegrability
import PathLaws.Whittaker.BarnesFirst
import PathLaws.Whittaker.GustafsonShiftAux
import PathLaws.Whittaker.GammaRatio

@[expose] public section

open Complex Filter MeasureTheory
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker

noncomputable section

open GustafsonShiftAux

private lemma distance_le_sum_abs {N : ℕ} (w : TodaState N) :
    spectralDistance w ≤ (N : ℝ) * ∑ i, |w i| := by
  -- Each coordinate appears in exactly N unordered pairs.
  classical
  calc
    spectralDistance w ≤
        ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (|w i| + |w j|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_sub _ _
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, |w i| := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      have hswap : (∑ i, ∑ j, if i < j then |w j| else 0) =
          ∑ i, ∑ j, if j < i then |w i| else 0 := Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ j : Fin (N + 1), if j ≠ i then |w i| else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          rcases lt_trichotomy i j with hij | hij | hij
          · simp [hij, hij.asymm, hij.ne.symm]
          · subst j
            simp
          · simp [hij, hij.asymm, hij.ne]
        _ = _ := by simp only [← Finset.sum_filter, Finset.filter_ne']
    _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]

private lemma density_exp_bound (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ w : TodaState N,
      |rho w| ≤ C * Real.exp (((Real.pi + δ) * N) * ∑ i, |w i|) := by
  obtain ⟨C, hC, hpair⟩ := pair_bounds hδ
  have hgap (d : ℝ) :
      |d * Real.sinh (Real.pi * d) / Real.pi| ≤ C * Real.exp ((Real.pi + δ) * |d|) := by
    have he : pairFactor ((d : ℂ) * I) = ↑(d * Real.sinh (Real.pi * d) / Real.pi) := by
      unfold pairFactor sineFactor
      rw [← mul_assoc (Real.pi : ℂ), ← ofReal_mul, Complex.sin_mul_I,
        ← ofReal_sinh, ofReal_div, ofReal_mul]
      calc
        _ = -((d : ℂ) * (Real.sinh (Real.pi * d) : ℂ)) * (I * I) / (Real.pi : ℂ) := by ring
        _ = _ := by rw [I_mul_I]; ring
    have hb := (hpair ((d : ℂ) * I) (by simp [mul_re])).1
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, mul_im, ofReal_re, ofReal_im,
      I_im, I_re, mul_one, mul_zero, add_zero] using hb
  let D := max 1 C
  refine ⟨(D ^ (N + 1)) ^ (N + 1), by dsimp [D]; positivity, fun w => ?_⟩
  -- Multiply the reflected pair estimates and spend the strict distance margin.
  unfold rho
  simp only [Finset.abs_prod]
  calc
    _ ≤ ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
        D * Real.exp ((Real.pi + δ) * |w i - w j|) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      exact fun i _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ =>
        (hgap (w j - w i)).trans (by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    _ ≤ _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]
      apply mul_le_mul
      · rw [← show (∏ _ : Fin (N + 1), D ^ (N + 1)) = (D ^ (N + 1)) ^ (N + 1) by simp]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
          pow_le_pow_right₀ (le_max_left _ _) (by
            simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin (N + 1)))) (i < ·)))
      · apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (distance_le_sum_abs w) (add_nonneg Real.pi_pos.le hδ.le)
      · positivity
      · positivity

private lemma numerator_continuous (N : ℕ) {r s : ℕ} (A : Fin r → ℂ) (B : Fin s → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Continuous (gustafsonNumerator A B : TodaState N → ℂ) := by
  have hΓ (z : ℂ) (hz : 0 < z.re) : ContinuousAt Gamma z := by
    apply continuousAt_Gamma
    intro m hm
    rw [hm, neg_re, natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  unfold gustafsonNumerator
  apply continuous_finsetProd
  intro j _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro a _
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hΓ _ (by simpa [mul_re] using hA a)).comp
      ((continuous_ofReal.comp (continuous_apply j)).const_mul I |>.const_add (A a)).continuousAt
  · apply continuous_finsetProd
    intro b _
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hΓ _ (by simpa [mul_re] using hB b)).comp
      (continuous_const.sub ((continuous_ofReal.comp (continuous_apply j)).const_mul I)).continuousAt

/-- Astra (8) and `gamma_strip` at order zero give a uniform exponential bound
for each Gamma factor as the real part of its argument ranges over a positive strip. -/
private theorem gamma_add_strip_bound (a : ℂ) (l u δ : ℝ) (hl : 0 < a.re + l)
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ z : ℂ, l ≤ z.re → z.re ≤ u →
      ‖Gamma (a + z)‖ ≤ C * Real.exp ((-Real.pi / 2 + δ) * |z.im|) := by
  obtain ⟨C, m, hC, hb⟩ := gamma_strip (a.re + l) (a.re + u) hl 0
  let D := (m.factorial : ℝ) / δ^m * Real.exp δ
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C * D * Real.exp ((Real.pi / 2 - δ) * |a.im|), by positivity, ?_⟩
  intro z hz₁ hz₂
  have h := hb (a + z) (by simpa only [add_re] using add_le_add_right hz₁ a.re)
    (by simpa only [add_re] using add_le_add_right hz₂ a.re)
  rw [iteratedDeriv_zero] at h
  calc
    ‖Gamma (a + z)‖ ≤ C * (1 + |(a + z).im|)^m *
        Real.exp (-Real.pi * |(a + z).im| / 2) := h
    _ ≤ C * (D * Real.exp (δ * |(a + z).im|)) *
        Real.exp (-Real.pi * |(a + z).im| / 2) := by
      gcongr
      exact PathLaws.Analysis.pow_le_exponential m hδ (abs_nonneg _)
    _ = C * D * Real.exp ((-Real.pi / 2 + δ) * |(a + z).im|) := by
      rw [mul_assoc C, mul_assoc D, ← Real.exp_add, ← mul_assoc C]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_assoc (C * D), ← Real.exp_add]
      gcongr
      have ht : |z.im| ≤ |(a + z).im| + |a.im| := by
        simpa only [add_im, add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (a.im + z.im) 0 a.im)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hδπ) (sub_nonneg.mpr ht)]

private lemma gamma_row_bound {N : ℕ} (A : Fin (N + 1) → ℂ) (B : Fin N → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ C > 0, ∀ v : ℝ,
      ‖(∏ a, Gamma (A a + I * v)) * (∏ b, Gamma (B b - I * v))‖ ≤
        C * Real.exp ((2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ) * |v|) := by
  have hγ (a : ℂ) (ha : 0 < a.re) :
      ∃ C > 0, ∀ v : ℝ, ‖Gamma (a + I * v)‖ ≤ C * Real.exp ((-Real.pi / 2 + δ) * |v|) := by
    obtain ⟨C, hC, hb⟩ := gamma_add_strip_bound a 0 0 δ (by simpa using ha) hδ hδπ
    refine ⟨C, hC, fun v => ?_⟩
    simpa [mul_im] using hb (I * v) (by simp [mul_re]) (by simp [mul_re])
  choose C hC hbC using fun a => hγ (A a) (hA a)
  choose D hD hbD using fun b => hγ (B b) (hB b)
  let t := fun v : ℝ => (-Real.pi / 2 + δ) * |v|
  refine ⟨(∏ a, C a) * (∏ b, D b),
    mul_pos (Finset.prod_pos fun a _ => hC a) (Finset.prod_pos fun b _ => hD b), fun v => ?_⟩
  have hD' (b : Fin N) : ‖Gamma (B b - I * v)‖ ≤ D b * Real.exp (t v) := by
    simpa only [t, ofReal_neg, mul_neg, ← sub_eq_add_neg, abs_neg] using hbD b (-v)
  calc
    _ ≤ (∏ a, C a * Real.exp (t v)) * (∏ b, D b * Real.exp (t v)) := by
      simp only [norm_mul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hbC a v))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => hD' b)) (by positivity)
        (Finset.prod_nonneg fun a _ => mul_nonneg (hC a).le (Real.exp_nonneg _))
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul]
      rw [mul_mul_mul_comm, ← Real.exp_add]
      have hrate : ((N + 1 : ℕ) : ℝ) * t v + (N : ℝ) * t v =
          (2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ) * |v| := by
        push_cast
        dsimp [t]
        ring
      rw [hrate]

private lemma numerator_integrable (N : ℕ) (A : Fin (N + 1) → ℂ) (B : Fin N → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) := by
  let δ := Real.pi / (16 * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hn : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hbudget : δ * ((N : ℝ) + 1) = Real.pi / 16 := by
    dsimp [δ]
    field_simp
  have hδπ : δ ≤ Real.pi / 2 := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hn), hbudget, Real.pi_pos]
  obtain ⟨C, hC, hrow⟩ := gamma_row_bound A B hA hB hδ hδπ
  obtain ⟨D, hD, hdensity⟩ := density_exp_bound N hδ
  let K : ℝ := (N + 1).factorial * (2 * Real.pi) ^ (N + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  -- Transfer the weighted integrability to Lebesgue measure by the paired density formula.
  let m : TodaState N → ℝ≥0∞ := fun w => ENNReal.ofReal (rho w / K)
  have hm : Measurable m := by unfold m rho; fun_prop
  have hmfin : ∀ᵐ w ∂(volume : Measure (TodaState N)), m w < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmeasure : sklyaninMeasure N = volume.withDensity m := by
    unfold sklyaninMeasure
    simp only [sklyanin_density_pair, ofReal_re, m, K]
  rw [hmeasure, integrable_withDensity_iff_integrable_smul' hm hmfin]
  refine (integrable_exp_sum (C ^ (N + 1) * D / K) (show 0 < Real.pi / 4 by positivity)).mono'
    (hm.ennreal_toReal.aestronglyMeasurable.smul (numerator_continuous N A B hA hB).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  have hnum := gamma_rows_product_bound w
    (fun i => (∏ a, Gamma (A a + I * w i)) * (∏ b, Gamma (B b - I * w i)))
    (fun _ => C) ((2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ)) (fun i => hrow (w i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnum
  -- There are N pair contributions per coordinate and 2N+1 Gamma factors.
  have hrate : (2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ) + (Real.pi + δ) * N ≤ -Real.pi / 4 := by
    nlinarith only [hbudget, hδ, Real.pi_pos]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ (|rho w| / K) * ‖gustafsonNumerator A B w‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change (ENNReal.ofReal (rho w / K)).toReal ≤ _
      rw [ENNReal.toReal_ofReal']
      exact max_le (div_le_div_of_nonneg_right (le_abs_self _) hK.le) (by positivity)
    _ ≤ (D * Real.exp (((Real.pi + δ) * N) * ∑ i, |w i|) / K) *
          (C ^ (N + 1) * Real.exp (((2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ)) * ∑ i, |w i|)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hdensity w) hK.le) hnum (norm_nonneg _) (by positivity)
    _ = (C ^ (N + 1) * D / K) * Real.exp
          (((2 * (N : ℝ) + 1) * (-Real.pi / 2 + δ) + (Real.pi + δ) * N) * ∑ i, |w i|) := by
      simp only [add_mul, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hrate])
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (by positivity)

private def gammaRatio (L : ℝ) (z : ℂ) : ℂ :=
  Gamma ((L : ℂ) + z) / (Gamma L * (L : ℂ) ^ z)

private lemma ratio_limit (z : ℂ) : Tendsto (fun L => gammaRatio L z) atTop (𝓝 1) := by
  have h := (gamma_ratio_locally_uniform 0).tendstoLocallyUniformlyOn (s := Set.univ)
  simpa only [iteratedDeriv_zero, gammaRatio] using h.tendsto_at (Set.mem_univ z)

private lemma gamma_div_eq_ratio {L : ℝ} (hL : 0 < L) (z : ℂ) :
    Gamma ((L : ℂ) + z) / Gamma L = gammaRatio L z * (L : ℂ) ^ z := by
  unfold gammaRatio
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr hL.ne')))]

private def remoteFactor (s L v : ℝ) : ℂ :=
  Complex.exp (I * ↑((Real.log L - s) * v)) *
    (Gamma ((L : ℂ) - I * v) / Gamma L)

private lemma remoteFactor_norm {L : ℝ} (hL : 0 < L) (s v : ℝ) :
    ‖remoteFactor s L v‖ ≤ 1 := by
  have hΓ : Gamma (L : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hL)
  rw [remoteFactor, norm_mul, Complex.norm_exp, norm_div]
  simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero,
    Real.exp_zero, one_mul, div_le_one (norm_pos_iff.mpr hΓ)]
  simpa only [ofReal_neg, mul_neg, ← sub_eq_add_neg] using gamma_norm_real_shift L (-v) hL

private lemma remoteFactor_limit (s v : ℝ) :
    Tendsto (fun L => remoteFactor s L v) atTop (𝓝 (Complex.exp (-I * ↑(s * v)))) := by
  have h := (ratio_limit (-(I * v))).const_mul (Complex.exp (-I * ↑(s * v)))
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  -- The power of L in the Gamma ratio cancels the log L part of the phase.
  rw [remoteFactor, sub_eq_add_neg (L : ℂ), gamma_div_eq_ratio hL,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hL.ne'), ← ofReal_log hL.le,
    mul_left_comm, ← Complex.exp_add, mul_comm (gammaRatio L (-(I * v)))]
  apply congrArg (· * gammaRatio L (-(I * v)))
  apply congrArg Complex.exp
  push_cast
  ring

private lemma normalized_integrand (N : ℕ) (A : Fin (N + 1) → ℂ)
    (B : Fin N → ℂ) (s L : ℝ) (w : TodaState N) :
    (Complex.exp (I * ↑((Real.log L - s) * trace w)) *
      gustafsonNumerator A (Fin.snoc B (L : ℂ)) w) / Gamma L ^ (N + 1) =
    (∏ j, remoteFactor s L (w j)) * gustafsonNumerator A B w := by
  unfold gustafsonNumerator trace
  simp only [Finset.mul_sum, ofReal_sum, Complex.exp_sum,
    ← Fin.prod_const (n := N + 1)]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.prod_univ_castSucc (fun b => Gamma (Fin.snoc (α := fun _ => ℂ) B (L : ℂ) b - I * w j))]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, remoteFactor]
  ring

private lemma phase_exponent {L : ℝ} (hL : 0 < L) (s : ℝ) (a b : ℂ) :
    (Complex.exp ((↑(Real.log L - s) : ℂ) * (b + L)) /
      (↑(1 + Real.exp (Real.log L - s)) : ℂ) ^ (a + b + L)) * (L : ℂ) ^ a =
    Complex.exp ((s : ℂ) * a -
      (↑(Real.log (1 + Real.exp s / L)) : ℂ) * (a + b + L)) := by
  have hbase : 0 < 1 + Real.exp (Real.log L - s) := by positivity
  have htail : 0 < 1 + Real.exp s / L := by positivity
  -- Factor the positive base before taking its real logarithm.
  have hlog : Real.log (1 + Real.exp (Real.log L - s)) =
      (Real.log L - s) + Real.log (1 + Real.exp s / L) := by
    have heq : 1 + Real.exp (Real.log L - s) =
        Real.exp (Real.log L - s) * (1 + Real.exp s / L) := by
      rw [Real.exp_sub, Real.exp_log hL]
      field_simp [hL.ne', Real.exp_ne_zero s]
      ring
    rw [heq, Real.log_mul (Real.exp_ne_zero _) htail.ne', Real.log_exp]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hbase.ne'), ← ofReal_log hbase.le, hlog,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hL.ne'), ← ofReal_log hL.le,
    div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private lemma phase_limit (s : ℝ) (a b : ℂ) :
    Tendsto (fun L : ℝ => Complex.exp ((s : ℂ) * a -
      (↑(Real.log (1 + Real.exp s / L)) : ℂ) * (a + b + L))) atTop
      (𝓝 (Complex.exp ((s : ℂ) * a - ↑(Real.exp s)))) := by
  -- The log times L tends to e^s, while the log times the fixed sum tends to zero.
  have hsmall : Tendsto (fun L : ℝ => Real.exp s / L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.exp s)
  have hbase : Tendsto (fun L : ℝ => 1 + Real.exp s / L) atTop (𝓝 1) := by
    simpa only [add_zero] using hsmall.const_add 1
  have hlog : Tendsto (fun L : ℝ => Real.log (1 + Real.exp s / L)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hbase
  have hlarge := Real.tendsto_mul_log_one_add_div_atTop (Real.exp s)
  have hsum := ((Complex.continuous_ofReal.tendsto _).comp hlog).mul_const (a + b)
    |>.add ((Complex.continuous_ofReal.tendsto _).comp hlarge)
  have hexp := (Complex.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := (s : ℂ) * a)).sub hsum)
  simp only [ofReal_zero, zero_mul, zero_add] at hexp
  refine hexp.congr fun L => ?_
  simp only [Function.comp_apply, ofReal_mul]
  ring_nf

private lemma value_limit (N : ℕ) (A : Fin (N + 1) → ℂ) (B : Fin N → ℂ) (s : ℝ) :
    Tendsto (fun L : ℝ =>
      let B' := Fin.snoc B (L : ℂ)
      let u := Real.log L - s
      (Complex.exp ((u : ℂ) * ∑ j, B' j) /
        (↑(1 + Real.exp u) : ℂ) ^ (∑ j, (A j + B' j)) *
        ∏ j, ∏ k, Gamma (A j + B' k)) / Gamma L ^ (N + 1)) atTop
      (𝓝 (Complex.exp ((s : ℂ) * (∑ j, A j) - ↑(Real.exp s)) *
        ∏ j, ∏ k, Gamma (A j + B k))) := by
  let a := ∑ j, A j
  let b := ∑ j, B j
  let Q := ∏ j, ∏ k, Gamma (A j + B k)
  have hr := tendsto_finsetProd Finset.univ (fun j _ => ratio_limit (A j))
  have h := (hr.mul (phase_limit s a b)).mul_const Q
  simp only [Finset.prod_const_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [Pi.mul_apply]
  have hprod : (∏ j, ∏ k, Gamma (A j + Fin.snoc (α := fun _ => ℂ) B (L : ℂ) k)) =
      Q * ∏ j, Gamma ((L : ℂ) + A j) := by
    dsimp only [Q]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_comm (A j) (L : ℂ)]
  have hsum : (∑ j, Fin.snoc (α := fun _ => ℂ) B (L : ℂ) j) = b + L := by
    simp only [b, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  -- Separate the Gamma cross terms and extract their common power L^a.
  rw [Finset.sum_add_distrib, hsum, hprod, ← Fin.prod_const (n := N + 1) (Gamma (L : ℂ))]
  rw [show a + (b + (L : ℂ)) = a + b + L by ring]
  let E := Complex.exp ((↑(Real.log L - s) : ℂ) * (b + L)) /
    (↑(1 + Real.exp (Real.log L - s)) : ℂ) ^ (a + b + L)
  have hsplit : E * (Q * ∏ j, Gamma ((L : ℂ) + A j)) / (∏ _ : Fin (N + 1), Gamma (L : ℂ)) =
      (∏ j, Gamma ((L : ℂ) + A j) / Gamma L) * E * Q := by
    rw [Finset.prod_div_distrib]
    ring
  rw [hsplit]
  simp only [gamma_div_eq_ratio hL, Finset.prod_mul_distrib]
  have hpow : (∏ j, (L : ℂ) ^ A j) = (L : ℂ) ^ a := by
    simp only [a, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hL.ne'), Complex.exp_sum,
      Finset.mul_sum]
  rw [hpow, ← phase_exponent hL]
  ring

/-- Kozlowski's Appendix B degenerates the normalized first Barnes identity.
Astra (B2) uses a positive real parameter, a fixed horizontal contour and a uniform
cutoff bound to obtain this guarded identity directly. -/
theorem barnes_second (N : ℕ) (A : Fin (N + 1) → ℂ) (B : Fin N → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (s : ℝ) :
    let f := fun w : TodaState N => Complex.exp (-Complex.I * ↑(s * trace w)) *
      gustafsonNumerator A B w
    Integrable f (sklyaninMeasure N) ∧
      (∫ w, f w ∂sklyaninMeasure N) =
        Complex.exp ((s : ℂ) * (∑ r, A r) - ↑(Real.exp s)) *
          ∏ j, ∏ k, Complex.Gamma (A j + B k) := by
  let μ := sklyaninMeasure N
  let f := fun w : TodaState N => Complex.exp (-I * ↑(s * trace w)) * gustafsonNumerator A B w
  let F := fun (L : ℝ) (w : TodaState N) =>
    (∏ j, remoteFactor s L (w j)) * gustafsonNumerator A B w
  let V := Complex.exp ((s : ℂ) * (∑ r, A r) - ↑(Real.exp s)) *
    ∏ j, ∏ k, Gamma (A j + B k)
  change Integrable f μ ∧ (∫ w, f w ∂μ) = V
  -- The residual numerator is absolutely integrable and the trace phase has unit norm.
  have hi := numerator_integrable N A B hA hB
  refine ⟨hi.bdd_mul (c := 1) (by unfold trace; fun_prop) (ae_of_all _ fun w => ?_), ?_⟩
  · rw [Complex.norm_exp]
    simp [mul_re]
  have hB' {L : ℝ} (hL : 0 < L) : ∀ j, 0 < (Fin.snoc (α := fun _ => ℂ) B (L : ℂ) j).re :=
    Fin.lastCases (by simpa only [Fin.snoc_last, ofReal_re] using hL)
      (fun j => by simpa only [Fin.snoc_castSucc] using hB j)
  -- Append the positive parameter to B and apply the first Barnes identity.
  have hfirst (L : ℝ) (hL : 0 < L) :=
    barnes_first N A (Fin.snoc B (L : ℂ)) hA (hB' hL) (Real.log L - s)
  have hmeas : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (F L) μ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun L hL => by
      simp_rw [F, ← normalized_integrand]
      exact ((hfirst L hL).1.div_const _).aestronglyMeasurable
  -- Bound each normalized extra factor by one and pass to the pointwise limit.
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ᵐ w ∂μ, ‖F L w‖ ≤ ‖gustafsonNumerator A B w‖ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ae_of_all _ fun w => by
      dsimp only [F]
      rw [norm_mul, norm_prod]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ =>
          remoteFactor_norm hL s (w j))) (norm_nonneg _)
  have hpoint (w : TodaState N) : Tendsto (fun L => F L w) atTop (𝓝 (f w)) := by
    have hp := (tendsto_finsetProd Finset.univ fun j _ => remoteFactor_limit s (w j)).mul_const
      (gustafsonNumerator A B w)
    simpa only [F, f, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ← ofReal_mul,
      trace] using hp
  have hI := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hi.norm
    (ae_of_all _ hpoint)
  -- The evaluated first Barnes side converges to V with the same normalization.
  have hV : Tendsto (fun L : ℝ => ∫ w, F L w ∂μ) atTop (𝓝 V) := by
    refine (value_limit N A B s).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp_rw [F, ← normalized_integrand]
    rw [integral_div, (hfirst L hL).2]
  exact tendsto_nhds_unique hI hV

end

end PathLaws.Whittaker
