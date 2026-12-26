module

public import PathLaws.Polymer.OCY.OcyQScaledKernel
public import PathLaws.Polymer.OCY.OcyQProductVertical
public import PathLaws.Polymer.OCY.OcyQVerticalPhase
public import PathLaws.Polymer.OCY.OcyQDetourPhase
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! The dilated BCF Mellin–Barnes integrand bound in Astra §2D. -/

open Set PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

private theorem mellin_gamma_height_bound {d D : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (s : ℂ) (hs : d ≤ |s.im| ∨ s.re = 1 / 2) :
    ‖Complex.Gamma (-s) * Complex.Gamma (1 + s)‖ ≤
      (2 * Real.pi + d⁻¹ + Real.pi * Real.exp (Real.pi * D)) *
        Real.exp (-Real.pi * |s.im|) := by
  obtain ⟨C, _, hC, hGamma⟩ := norm_bcf_mellin_gamma_le d hd
  let x := 2 * (Real.pi * d)
  have hx : 0 < x := by dsimp [x]; positivity
  -- Isolate the inverse-height growth in the constant of the Gamma estimate.
  have hExp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 (by
      linarith only [Real.add_one_le_exp x])
  have hden : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    calc
      x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hExp 1
  have hfirst : 2 * Real.pi / (1 - Real.exp (-x)) ≤ 2 * Real.pi + d⁻¹ := by
    calc
      _ ≤ 2 * Real.pi / (x / (1 + x)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by dsimp [x]; field_simp; ring
  have hsecond : Real.pi * Real.exp (Real.pi * d) ≤
      Real.pi * Real.exp (Real.pi * D) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD Real.pi_pos.le)) Real.pi_pos.le
  apply (hGamma s hs).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [hC, neg_mul]
  exact max_le (hfirst.trans (le_add_of_nonneg_right
    (mul_nonneg Real.pi_pos.le (Real.exp_pos (Real.pi * D)).le)))
    (hsecond.trans (le_add_of_nonneg_left (by positivity)))

private theorem mellin_chart_bounds {R d t : ℝ} (hR : 1 ≤ R) (hd : 0 < d) :
    let s := mellinBarnesLine R d t
    (s.1.re = R ∨ s.1.re ∈ Icc (1 / 2) R ∧ |s.1.im| ≤ d) ∧
      (d ≤ |s.1.im| ∨ s.1.re = 1 / 2) ∧
      |t| - 3 ≤ |s.1.im| ∧ ‖s.2‖ ≤ R + 2 * d := by
  intro s
  have htan : 1 ≤ R + 2 * d := by linarith only [hR, hd]
  -- The wings have unit tangent, real part R, and a shifted height.
  by_cases h₀ : t < 0
  · have hi : t - d < 0 := by linarith only [h₀, hd]
    simp only [s, mellinBarnesLine, ite_eq_left h₀, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
      neg_zero, add_zero, zero_add, Complex.norm_I]
    rw [abs_of_neg hi, abs_of_neg h₀]
    exact ⟨Or.inl trivial, Or.inl (by linarith only [h₀]), by linarith only [hd], htan⟩
  by_cases h₃ : t < 3
  · -- On the detour use the accepted chart bounds and the bounded t interval.
    have ht : 0 ≤ t := le_of_not_gt h₀
    obtain ⟨⟨hx, hR', hy⟩, hp, hk⟩ :=
      bcf_ocy_detour_bounds (R := R) (by linarith only [hR]) hd ⟨ht, h₃⟩
    refine ⟨Or.inr ⟨⟨hx, hR'⟩, hy⟩, hp, ?_, hk⟩
    rw [abs_of_nonneg ht]
    exact (sub_nonpos.mpr h₃.le).trans (abs_nonneg _)
  · have ht : 3 ≤ t := le_of_not_gt h₃
    have hi : 0 ≤ t - 3 + d := by linarith only [ht, hd]
    simp only [s, mellinBarnesLine, ite_eq_right h₀, ite_eq_right h₃,
      ite_eq_right (show ¬ t < 1 by linarith only [ht]),
      ite_eq_right (show ¬ t < 2 by linarith only [ht]),
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add, Complex.norm_I]
    rw [abs_of_nonneg hi, abs_of_nonneg (by linarith only [ht] : 0 ≤ t)]
    exact ⟨Or.inl trivial, Or.inl (by linarith only [ht]), by linarith only [hd], htan⟩

private theorem norm_q_outer_tangent (a t : ℝ) : ‖(qLaplaceContour a t).2‖ = 1 := by
  have hsq : ‖(qLaplaceContour a t).2‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simp only [qLaplaceContour, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, sub_zero]
    split_ifs <;> simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero] <;>
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

private noncomputable def logScaledArgument (N : ℕ) (u ε : PositiveTime) : ℝ :=
  Real.log ((ε.1 / (1 - (qWhittakerQ ε).1)) ^ (N + 1) * u.1)

private theorem log_scaled_argument_le (N : ℕ) (u ε : PositiveTime)
    (hε : ε.1 ≤ Real.log 2) :
    logScaledArgument N u ε ≤ Real.log (2 ^ (N + 1) * u.1) := by
  have hhalf : 1 / 2 ≤ Real.exp (-ε.1) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hε)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [one_div] using h
  -- The tangent inequality for exp controls the ratio ε/(1-q).
  have hprod := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε.1)
    (Real.exp_pos (-ε.1)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
  have hmul := mul_le_mul_of_nonneg_left hhalf ε.2.le
  have hq : 0 < 1 - (qWhittakerQ ε).1 := sub_pos.mpr (qWhittakerQ ε).2.2
  have hratio : ε.1 / (1 - (qWhittakerQ ε).1) ≤ 2 := by
    apply (div_le_iff₀ hq).2
    change ε.1 ≤ 2 * (1 - Real.exp (-ε.1))
    linarith only [hprod, hmul]
  exact Real.log_le_log (mul_pos (pow_pos (div_pos ε.2 hq) _) u.2)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg ε.2.le hq.le) hratio _) u.2.le)

private theorem log_zeta_split (N : ℕ) (τ u ε : PositiveTime) :
    Real.log (-(bcfQScaledZeta N τ ε u).1) =
      logScaledArgument N u ε + τ.1 / ε.1 +
        (N + 1 : ℝ) * Real.log (1 - (qWhittakerQ ε).1) := by
  have he := ε.2.ne'
  have hu := u.2.ne'
  have hq : 1 - (qWhittakerQ ε).1 ≠ 0 := (sub_pos.mpr (qWhittakerQ ε).2.2).ne'
  unfold logScaledArgument
  change Real.log (-(-(ε.1 ^ (N + 1) * Real.exp (τ.1 / ε.1) * u.1))) = _
  rw [neg_neg, Real.log_mul (mul_ne_zero (pow_ne_zero _ he) (Real.exp_ne_zero _)) hu,
    Real.log_mul (pow_ne_zero _ he) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (pow_ne_zero _ (div_ne_zero he hq)) hu, Real.log_pow, Real.log_pow,
    Real.log_div he hq, Nat.cast_add, Nat.cast_one]
  ring

private theorem norm_scaled_integrand_eq (N : ℕ) (τ u ε : PositiveTime) (r r' t : ℝ) :
    let q := qWhittakerQ ε
    let w := (qLaplaceContour q.1 (ε.1 * r)).1
    let w' := (qLaplaceContour q.1 (ε.1 * r')).1
    let s := mellinBarnesLine (bcfQScaledOffset ε r) (bcfQScaledHeight ε r) t
    let z := Complex.exp ((Real.log q.1 : ℂ) * s.1) * w
    ‖bcfQScaledIntegrand N τ u ε r r' t‖ =
      ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ *
        (Real.exp (bcfQCenteredRealPhase τ ε r s.1 + logScaledArgument N u ε * s.1.re) *
          ‖bcfQNormalizedProduct ε r s.1‖ ^ (N + 1)) *
        (ε.1 / ‖z - w'‖) * ‖s.2‖ / (2 * Real.pi) ^ 2 := by
  intro q w w' s z
  have hlog : Real.log q.1 = -ε.1 := Real.log_exp _
  have hphase : bcfQCenteredRealPhase τ ε r s.1 =
      τ.1 / ε.1 * s.1.re + τ.1 / ε.1 ^ 2 * (z - w).re := by
    have hz : w * Complex.exp (-(ε.1 : ℂ) * s.1) = z := by
      dsimp only [z]
      rw [hlog, Complex.ofReal_neg, mul_comm]
    change τ.1 / ε.1 ^ 2 * (ε.1 * s.1.re + (w * _).re - w.re) = _
    rw [hz, Complex.sub_re]
    field_simp [ε.2.ne']
    ring
  -- Center the spectral parameter and insert the normalized Pochhammer quotient.
  have hprod : ‖bcfQNormalizedProduct ε r s.1‖ =
      Real.exp (Real.log (1 - q.1) * s.1.re) *
        ‖qPochhammerInf q z / qPochhammerInf q w‖ := by
    dsimp only [bcfQNormalizedProduct, z]
    rw [hlog, Complex.ofReal_neg, neg_mul, mul_comm _ w, norm_mul, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have harg :
      Real.exp (Real.log (-(bcfQScaledZeta N τ ε u).1) * s.1.re) *
        Real.exp (τ.1 / ε.1 ^ 2 * (z - w).re) =
      Real.exp (bcfQCenteredRealPhase τ ε r s.1 + logScaledArgument N u ε * s.1.re) *
        Real.exp (Real.log (1 - q.1) * s.1.re) ^ (N + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hphase, log_zeta_split,
      Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hscale (x : ℝ) : ε.1 * x / ε.1 = x :=
    mul_div_cancel_left₀ x ε.2.ne'
  have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg (by positivity)]
  unfold bcfQScaledIntegrand qFredholmIntegrand
  dsimp only
  rw [hscale, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_div,
    norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_pow, norm_pow,
    Complex.norm_of_nonneg ε.2.le, norm_q_outer_tangent, hnorm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, qWhittakerGamma, mul_one]
  change ε.1 * (‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ *
      Real.exp (Real.log (-(bcfQScaledZeta N τ ε u).1) * s.1.re) *
      Real.exp (τ.1 / ε.1 ^ 2 * (z - w).re) / ‖z - w'‖ *
      ‖qPochhammerInf q z / qPochhammerInf q w‖ ^ (N + 1) * ‖s.2‖ /
      (2 * Real.pi) ^ 2) = _
  rw [hprod, mul_pow, mul_assoc ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖, harg]
  ring

private theorem exp_mul_product_le {p C E F : ℝ} (n : ℕ)
    (hp : 0 ≤ p) (hprod : p ≤ C * Real.exp E) :
    Real.exp F * p ^ n ≤ C ^ n * Real.exp (F + (n : ℝ) * E) := by
  calc
    _ ≤ Real.exp F * (C * Real.exp E) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hprod _) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, Real.exp_add, Real.exp_nat_mul]; ring

private theorem centered_product_bound (N : ℕ) (τ u : PositiveTime) :
    ∃ M > (0 : ℝ), ∃ a > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < δ → ∀ (r : ℝ) (s : ℂ),
        (s.re = bcfQScaledOffset ε r ∨
          s.re ∈ Icc (1 / 2) (bcfQScaledOffset ε r) ∧ |s.im| ≤ bcfQScaledHeight ε r) →
        0 ≤ s.re → bcfQScaledHeight ε r ≤ Real.tan (Real.pi / 8) / 4 →
        Real.exp (bcfQCenteredRealPhase τ ε r s + logScaledArgument N u ε * s.re) *
          ‖bcfQNormalizedProduct ε r s‖ ^ (N + 1) ≤ M * Real.exp (-a * |r|) := by
  let A := Real.log (2 ^ (N + 1) * u.1)
  let n := N + 1
  obtain ⟨CH, hCH, BH, _, hstrip⟩ := bcf_q_normalized_product_strip
  obtain ⟨CV, hCV, BV, _, δV, hδV, hvert⟩ := bcf_q_normalized_product_vertical
  obtain ⟨FH, aH, haH, δH, hδH, hphaseH⟩ := bcf_q_scaled_detour_phase τ (A + n * BH)
  obtain ⟨FV, aV, haV, δP, hδP, hphaseV⟩ :=
    bcf_q_scaled_vertical_phase τ (A + n * BV) (n * Real.pi / 2)
  let δ := min (Real.log 2) (min δV (min δH δP))
  refine ⟨max (CH ^ n * Real.exp FH) (CV ^ n * Real.exp FV), ?_,
    min aH aV, lt_min haH haV, δ,
    lt_min (Real.log_pos (by norm_num)) (lt_min hδV (lt_min hδH hδP)), ?_⟩
  · exact (mul_pos (pow_pos hCH _) (Real.exp_pos _)).trans_le (le_max_left _ _)
  intro ε hε r s hchart hx hd
  obtain ⟨hεlog, hε⟩ := lt_min_iff.mp hε
  obtain ⟨hεV, hε⟩ := lt_min_iff.mp hε
  obtain ⟨hεH, hεP⟩ := lt_min_iff.mp hε
  have harg := mul_le_mul_of_nonneg_right (log_scaled_argument_le N u ε hεlog.le) hx
  have hcompare {C F a : ℝ} (hC : 0 < C)
      (hM : C ^ n * Real.exp F ≤ max (CH ^ n * Real.exp FH) (CV ^ n * Real.exp FV))
      (ha : min aH aV ≤ a) {E : ℝ} (hprod : ‖bcfQNormalizedProduct ε r s‖ ≤ C * Real.exp E)
      (hphase : bcfQCenteredRealPhase τ ε r s + logScaledArgument N u ε * s.re +
        (n : ℝ) * E ≤ F - a * |r|) :
      Real.exp (bcfQCenteredRealPhase τ ε r s + logScaledArgument N u ε * s.re) *
        ‖bcfQNormalizedProduct ε r s‖ ^ (N + 1) ≤
        max (CH ^ n * Real.exp FH) (CV ^ n * Real.exp FV) *
          Real.exp (-min aH aV * |r|) := by
    calc
      _ ≤ C ^ n * Real.exp (bcfQCenteredRealPhase τ ε r s +
          logScaledArgument N u ε * s.re + (n : ℝ) * E) :=
        exp_mul_product_le n (norm_nonneg _) hprod
      _ ≤ C ^ n * Real.exp (F + -a * |r|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hphase]))
          (pow_nonneg hC.le _)
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul hM (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg ha) (abs_nonneg _))) (Real.exp_pos _).le
          ((mul_pos (pow_pos hC _) (Real.exp_pos _)).le.trans hM)
  rcases hchart with hR | ⟨hs, hy⟩
  · -- Use the same principal-period representative in the product and phase bounds.
    obtain ⟨Y, hY, hperiod, hprod⟩ := hvert ε hεV r s.im
    have hrepr : ((bcfQScaledOffset ε r : ℝ) : ℂ) + (s.im : ℂ) * Complex.I = s := by
      rw [← hR, Complex.re_add_im]
    have hphase := hphaseV ε hεP r s.im Y hY hperiod
    rw [hrepr] at hprod hphase
    refine hcompare hCV (le_max_right _ _) (min_le_right _ _) hprod ?_
    rw [← hR] at hphase ⊢
    linarith only [harg, hphase]
  · -- On the finite detour the strip growth is absorbed by the centered phase.
    have hprod := hstrip ε hεlog.le r s hx (hy.trans hd)
    have hphase := hphaseH ε hεH r s hs hy
    refine hcompare hCH (le_max_left _ _) (min_le_left _ _) hprod ?_
    linarith only [harg, hphase]

private theorem quadratic_mul_exp_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-a * x) ≤
      (1 + (a / 4)⁻¹) ^ 2 * Real.exp (-(a / 2) * x) := by
  let b := a / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hone : 1 ≤ Real.exp (b * x) := Real.one_le_exp (mul_nonneg hb.le hx)
  have hx' : x ≤ b⁻¹ * Real.exp (b * x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb]
    linarith only [Real.add_one_le_exp (b * x)]
  have hsum := add_le_add hone hx'
  rw [← one_add_mul] at hsum
  calc
    _ ≤ ((1 + b⁻¹) * Real.exp (b * x)) ^ 2 * Real.exp (-a * x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum 2) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp (b * x)), ← Real.exp_add, mul_assoc, ← Real.exp_add,
        show b * x + b * x + -a * x = -(a / 2) * x by dsimp [b]; ring]

/-- Astra §2D, (1), for BCF `445`. The dilated integrand has a common
exponential majorant in the row and the inner integration parameter. -/
theorem bcf_q_scaled_integrand_majorant (N : ℕ) (τ u : PositiveTime) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < ε₀ → ∀ r r' t : ℝ,
        ‖bcfQScaledIntegrand N τ u ε r r' t‖ ≤
          C * Real.exp (-a * |r|) * Real.exp (-Real.pi * |t|) := by
  obtain ⟨c, hc, K, hK, δG, hδG, hgeom⟩ := bcf_q_scaled_geometry
  obtain ⟨M, hM, a, ha, δP, hδP, hprod⟩ := centered_product_bound N τ u
  let d₀ := Real.tan (Real.pi / 8) / 4
  have hd₀ : 0 < d₀ := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])) (by norm_num)
  let G := 2 * Real.pi + K + Real.pi * Real.exp (Real.pi * d₀)
  let T := K + 2 * d₀
  let C := G * Real.exp (Real.pi * 3) * M * c⁻¹ * T / (2 * Real.pi) ^ 2
  have hG : 0 < G := by dsimp [G]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * (1 + (a / 4)⁻¹) ^ 2, by positivity, a / 2, by positivity,
    min δG δP, lt_min hδG hδP, ?_⟩
  intro ε hε r r' t
  obtain ⟨hεG, hεP⟩ := lt_min_iff.mp hε
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  let w' := (qLaplaceContour q.1 (ε.1 * r')).1
  let R := bcfQScaledOffset ε r
  let d := bcfQScaledHeight ε r
  let s := mellinBarnesLine R d t
  let z := Complex.exp ((Real.log q.1 : ℂ) * s.1) * w
  obtain ⟨hR, hd, hd', hR', hinv, hstrip, hvert⟩ := hgeom ε hεG r r'
  obtain ⟨hchart, hpole, ht, htan⟩ := mellin_chart_bounds (t := t) hR hd
  have hx : 0 ≤ s.1.re := by
    rcases hchart with h | ⟨h, _⟩
    · rw [h]
      exact zero_le_one.trans hR
    · exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1
  -- The Cauchy gap cancels the dilation; the inner tangent costs one row factor.
  have hgap : c * ε.1 ≤ ‖z - w'‖ :=
    hchart.elim (hvert s.1) (fun ⟨hs, hy⟩ => hstrip s.1 hs.1 hy)
  have hsep : ε.1 / ‖z - w'‖ ≤ c⁻¹ := by
    calc
      _ ≤ ε.1 / (c * ε.1) :=
        div_le_div_of_nonneg_left ε.2.le (mul_pos hc ε.2) hgap
      _ = _ := by field_simp [ε.2.ne']
  have hrow : 1 ≤ 1 + |r| := le_add_of_nonneg_right (abs_nonneg _)
  have htan' : ‖s.2‖ ≤ T * (1 + |r|) := by
    have hdrow := le_mul_of_one_le_right (show 0 ≤ 2 * d₀ by positivity) hrow
    calc
      _ ≤ R + 2 * d := htan
      _ ≤ K * (1 + |r|) + 2 * d₀ * (1 + |r|) :=
        add_le_add hR' ((mul_le_mul_of_nonneg_left hd' (by norm_num)).trans hdrow)
      _ = _ := by dsimp [T]; ring
  -- The Gamma estimate costs the other row factor and gives exp(−π|t|).
  have hΓC : 2 * Real.pi + d⁻¹ + Real.pi * Real.exp (Real.pi * d₀) ≤ G * (1 + |r|) := by
    have hpi := le_mul_of_one_le_right (show 0 ≤ 2 * Real.pi by positivity) hrow
    have he := le_mul_of_one_le_right (show 0 ≤ Real.pi * Real.exp (Real.pi * d₀) by positivity)
      hrow
    calc
      _ ≤ 2 * Real.pi * (1 + |r|) + K * (1 + |r|) +
          (Real.pi * Real.exp (Real.pi * d₀)) * (1 + |r|) := add_le_add (add_le_add hpi hinv) he
      _ = _ := by dsimp [G]; ring
  have hΓ : ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ ≤
      G * (1 + |r|) * (Real.exp (Real.pi * 3) * Real.exp (-Real.pi * |t|)) := by
    refine (mellin_gamma_height_bound hd hd' s.1 hpole).trans ?_
    refine mul_le_mul hΓC ?_ (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le])
  have hcenter := hprod ε hεP r s.1 hchart hx hd'
  -- Multiply the bounds including both contour tangents and the Fredholm normalization.
  rw [norm_scaled_integrand_eq]
  change ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)‖ * _ *
    (ε.1 / ‖z - w'‖) * ‖s.2‖ / (2 * Real.pi) ^ 2 ≤ _
  calc
    _ ≤ (G * (1 + |r|) * (Real.exp (Real.pi * 3) * Real.exp (-Real.pi * |t|))) *
        (M * Real.exp (-a * |r|)) * c⁻¹ * (T * (1 + |r|)) / (2 * Real.pi) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul (mul_le_mul hΓ hcenter (by positivity) (by positivity))
          hsep (div_nonneg ε.2.le (norm_nonneg _)) (by positivity)) htan' (norm_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = C * ((1 + |r|) ^ 2 * Real.exp (-a * |r|)) * Real.exp (-Real.pi * |t|) := by
      dsimp [C]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (quadratic_mul_exp_le ha (abs_nonneg r)) hC.le)
        (Real.exp_pos _).le

end KPZErgodicity.GridTail
