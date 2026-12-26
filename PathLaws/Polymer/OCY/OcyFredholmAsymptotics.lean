module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsAux
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! # Gamma phase estimates and limiting parameters for the BCF determinant limit -/

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- BCF `CaCsdef` and `kvvprime`. The finite-rank integrand is absolutely
integrable on the prescribed inner contour by `integrable_bcf_ocy_integrand`. -/
theorem bcf_ocy_integrand_integrable (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    Integrable (bcfOcyIntegrand N τ u r r') := by
  exact integrable_bcf_ocy_integrand N τ u r r'

private def logGammaSummand (n : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / ((n : ℂ) + 1) - (Complex.log (z + n) - Complex.log ((n : ℂ) + 1))

private def digammaSummand (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹

private theorem logGammaSummand_hasDerivAt (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (logGammaSummand n) (digammaSummand n z) z := by
  have h₁ := ((hasDerivAt_id z).sub_const 1).div_const ((n : ℂ) + 1)
  have hz' : z + n ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity)
  have h₂ := (Complex.hasDerivAt_log hz').comp z ((hasDerivAt_id z).add_const (n : ℂ))
  have hd := h₁.sub (h₂.sub_const (Complex.log ((n : ℂ) + 1)))
  change HasDerivAt (logGammaSummand n)
    (1 / ((n : ℂ) + 1) - (z + n)⁻¹ * 1) z at hd
  simpa only [digammaSummand, one_div, mul_one] using hd

private theorem norm_add_natCast_lower {δ : ℝ} (hδ : δ ≤ 1) {z : ℂ}
    (hz : δ ≤ z.re) (n : ℕ) : δ * ((n : ℝ) + 1) ≤ ‖z + n‖ := calc
  δ * ((n : ℝ) + 1) ≤ z.re + n := by
    nlinarith only [hz, mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  _ = (z + n).re := by rw [Complex.add_re, Complex.natCast_re]
  _ ≤ _ := Complex.re_le_norm _

private theorem norm_digammaSummand_le {δ R : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {z : ℂ} (hz : δ ≤ z.re) (hR : ‖z - 1‖ ≤ R) (n : ℕ) :
    ‖digammaSummand n z‖ ≤ (R / δ) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hzn := norm_add_natCast_lower hδ' hz n
  have hzn_pos : 0 < ‖z + n‖ := (mul_pos hδ hn).trans_le hzn
  have ha : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hb : z + n ≠ 0 := norm_pos_iff.mp hzn_pos
  have heq : digammaSummand n z = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
    unfold digammaSummand
    field_simp [ha, hb]
    ring
  rw [heq, norm_div, norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  calc
    _ ≤ R / (((n : ℝ) + 1) * (δ * ((n : ℝ) + 1))) := by
      gcongr
      exact (norm_nonneg _).trans hR
    _ = _ := by
      rw [show (n + 1 : ℝ) * (δ * (n + 1)) = δ * (n + 1) ^ 2 by ring, div_mul_eq_div_div,
        div_eq_mul_inv (R / δ)]

private theorem logGammaSeries_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n => logGammaSummand n z) ∧ Summable (fun n => digammaSummand n z) ∧
    HasDerivAt (fun w => ∑' n, logGammaSummand n w) (∑' n, digammaSummand n z) z := by
  -- Bound the derivatives on an open convex set containing both 1 and z.
  let δ := min (z.re / 2) (1 / 2)
  let R := ‖z - 1‖ + 1
  let U := {w : ℂ | δ < w.re} ∩ Metric.ball 1 R
  let u (n : ℕ) := (R / δ) * (((n : ℝ) + 1) ^ 2)⁻¹
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hU' : IsPreconnected U := ((convex_halfSpace_re_gt δ).inter (convex_ball 1 R)).isPreconnected
  have hδz : δ < z.re := (min_le_left _ _).trans_lt (by linarith only [hz] : z.re / 2 < z.re)
  have h₁ : (1 : ℂ) ∈ U := ⟨by change δ < (1 : ℂ).re; rwa [Complex.one_re],
    Metric.mem_ball_self (by dsimp [R]; positivity)⟩
  have hzU : z ∈ U := ⟨hδz,
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; dsimp [R]; linarith)⟩
  have hu : Summable u := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have ht := (summable_nat_add_iff 1).2 hp
    simpa only [u, Nat.cast_add, Nat.cast_one] using ht.mul_left (R / δ)
  have hd n w (hw : w ∈ U) := logGammaSummand_hasDerivAt n (hδ.trans hw.1)
  have hb n w (hw : w ∈ U) : ‖digammaSummand n w‖ ≤ u n :=
    norm_digammaSummand_le hδ hδ'.le hw.1.le
      (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hw.2).le) n
  have hzero : Summable (fun n => logGammaSummand n 1) := by
    simp only [logGammaSummand, sub_self, zero_div, add_comm (1 : ℂ), summable_zero]
  -- Apply the summable derivative bound to the compensated logarithmic series.
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hu hU hU' hd hb h₁ hzero hzU,
    hu.of_norm_bounded (fun n => hb n z hzU),
    hasDerivAt_tsum_of_isPreconnected hu hU hU' hd hb h₁ hzero hzU⟩

private theorem gammaSeq_div_gammaSeq_one {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq z n / Complex.GammaSeq 1 n =
      Complex.exp (((Real.log n : ℝ) - (harmonic (n + 1) : ℝ) : ℝ) * (z - 1) +
        ∑ j ∈ Finset.range (n + 1), logGammaSummand j z) := by
  classical
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos (j : ℕ) : 0 < (z + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity
  have hz_ne (j : ℕ) : z + (j : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (hpos j))
  have hnum (j : ℕ) : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  have hharmonic : (harmonic (n + 1) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), ((j : ℂ) + 1)⁻¹ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  have hsum :
      (∑ j ∈ Finset.range (n + 1), logGammaSummand j z) =
        (z - 1) * (harmonic (n + 1) : ℂ) -
          ∑ j ∈ Finset.range (n + 1), (Complex.log (z + j) - Complex.log ((j : ℂ) + 1)) := by
    simp only [logGammaSummand, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum, hharmonic]
  -- The harmonic terms cancel before the exponential is expanded into the finite product.
  rw [hsum, Complex.ofReal_sub, Complex.natCast_log, Complex.ofReal_ratCast,
    show (Complex.log n - (harmonic (n + 1) : ℂ)) * (z - 1) +
        ((z - 1) * (harmonic (n + 1) : ℂ) -
          ∑ j ∈ Finset.range (n + 1), (Complex.log (z + j) - Complex.log ((j : ℂ) + 1))) =
        Complex.log n * (z - 1) +
          ∑ j ∈ Finset.range (n + 1), (Complex.log ((j : ℂ) + 1) - Complex.log (z + j)) by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring,
    Complex.exp_add, ← Complex.cpow_def_of_ne_zero hn', Complex.exp_sum, Complex.cpow_sub _ _ hn']
  simp_rw [Complex.exp_sub, Complex.exp_log (hnum _), Complex.exp_log (hz_ne _),
    Finset.prod_div_distrib, Complex.GammaSeq, Complex.cpow_one, add_comm (1 : ℂ)]
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hp : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hz_ne j
  have hp' : (∏ j ∈ Finset.range (n + 1), ((j : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hnum j
  field_simp [hn', hfn, hp, hp']

private theorem gamma_eq_exp_logGammaSeries {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z =
      Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * (z - 1) +
        ∑' n, logGammaSummand n z) := by
  -- Euler's Gamma limit and the harmonic-number limit fix the linear coefficient.
  have hi : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have hh := Real.tendsto_harmonic_sub_log.neg.sub hi
  have hh' : Tendsto (fun n : ℕ => Real.log n - (harmonic (n + 1) : ℝ))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hl := hh.congr (f₂ := fun n : ℕ => Real.log n - (harmonic (n + 1) : ℝ)) (fun n => by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      ring)
    simpa only [sub_zero] using hl
  have hsum := (logGammaSeries_hasDerivAt hz).1.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hexp := (((Complex.continuous_ofReal.continuousAt.tendsto.comp hh').mul_const
    (z - 1)).add hsum).cexp
  have hGamma := (Complex.GammaSeq_tendsto_Gamma z).div
    (Complex.GammaSeq_tendsto_Gamma 1) (by rw [Complex.Gamma_one]; exact one_ne_zero)
  have hGamma' : Tendsto (fun n => Complex.GammaSeq z n / Complex.GammaSeq 1 n)
      atTop (𝓝 (Complex.Gamma z)) := by simpa only [Pi.div_def, Complex.Gamma_one, div_one] using hGamma
  exact tendsto_nhds_unique hGamma' ((by simpa only [Complex.ofReal_neg, Function.comp_apply]
    using hexp : Tendsto _ _ _).congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact (gammaSeq_div_gammaSeq_one hz hn).symm))

private theorem rightHalfPlane_eventually {z : ℂ} (hz : 0 < z.re) :
    ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz

/-- BCF `PFeqKappa` and `PFeqF`. The digamma series converges absolutely
and gives the logarithmic derivative of Gamma in the right half-plane. -/
theorem bcf_digamma_series {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) ∧
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) := by
  obtain ⟨_, hsum, hd⟩ := logGammaSeries_hasDerivAt hz
  refine ⟨hsum, ?_⟩
  -- Differentiate the exponential representation, then divide by Gamma.
  have heq := (rightHalfPlane_eventually hz).mono (fun _ hw => gamma_eq_exp_logGammaSeries hw)
  have he := (((hasDerivAt_id z).sub_const 1).const_mul
    (-(Real.eulerMascheroniConstant : ℂ))).add hd
  have hg := he.cexp.congr_of_eventuallyEq heq
  have hne : Complex.Gamma z ≠ 0 := by rw [gamma_eq_exp_logGammaSeries hz]; exact Complex.exp_ne_zero _
  rw [Complex.digamma_def, logDeriv_apply, hg.deriv]
  simp only [Pi.add_apply, id_eq, mul_one]
  rw [← gamma_eq_exp_logGammaSeries hz, mul_comm, mul_div_cancel_right₀ _ hne]
  rfl

private theorem norm_inv_power_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {z : ℂ}
    (hz : δ ≤ z.re) (n p : ℕ) :
    ‖((z + n) ^ p)⁻¹‖ ≤ (δ ^ p)⁻¹ * (((n : ℝ) + 1) ^ p)⁻¹ := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := norm_add_natCast_lower hδ' hz n
  rw [norm_inv, norm_pow, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos (mul_pos hδ hn) _) (pow_le_pow_left₀ (by positivity) h _)

private theorem summable_inv_power (δ : ℝ) {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ => (δ ^ p)⁻¹ * (((n : ℝ) + 1) ^ p)⁻¹) := by
  have hs := (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := p)).2 hp)
  simpa only [Nat.cast_add, Nat.cast_one] using hs.mul_left ((δ ^ p)⁻¹)

private theorem bcf_hasDerivAt_digamma {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (∑' n : ℕ, ((z + n) ^ 2)⁻¹) z := by
  let δ := min (z.re / 2) 1
  let U := {w : ℂ | δ < w.re}
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hzU : z ∈ U := (min_le_left _ _).trans_lt (by linarith only [hz] : z.re / 2 < z.re)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU' : IsPreconnected U := (convex_halfSpace_re_gt δ).isPreconnected
  -- Differentiate each reciprocal using a summable inverse-square bound.
  have hd (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (digammaSummand n) (((w + n) ^ 2)⁻¹) w := by
    have h : 0 < (w + (n : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      exact add_pos_of_pos_of_nonneg (hδ.trans hw) (Nat.cast_nonneg n)
    have he := ((hasDerivAt_id w).add_const (n : ℂ)).inv (Complex.slitPlane_ne_zero (Or.inl h))
    have hf := he.const_sub (((n : ℂ) + 1)⁻¹)
    change HasDerivAt (digammaSummand n) (-(-1 / (w + n) ^ 2)) w at hf
    simpa only [neg_div, neg_neg, one_div] using hf
  have hs := hasDerivAt_tsum_of_isPreconnected (summable_inv_power δ (by decide : 1 < 2))
    hU hU' hd (fun n w hw => norm_inv_power_le hδ hδ' hw.le n 2) hzU
    (bcf_digamma_series hz).1 hzU
  exact (hs.const_add (-(Real.eulerMascheroniConstant : ℂ))).congr_of_eventuallyEq
    ((rightHalfPlane_eventually hz).mono (fun _ hw => (bcf_digamma_series hw).2))

private theorem hasDerivAt_inv_power_sum {p : ℕ} (hp : 1 < p) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, ((w + n) ^ p)⁻¹)
      (-(p : ℂ) * ∑' n : ℕ, ((z + n) ^ (p + 1))⁻¹) z := by
  let δ := min (z.re / 2) 1
  let U := {w : ℂ | δ < w.re}
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hzU : z ∈ U := (min_le_left _ _).trans_lt (by linarith only [hz] : z.re / 2 < z.re)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU' : IsPreconnected U := (convex_halfSpace_re_gt δ).isPreconnected
  have hd (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (fun t : ℂ => ((t + n) ^ p)⁻¹)
        (-(p : ℂ) * ((w + n) ^ (p + 1))⁻¹) w := by
    have h : 0 < (w + (n : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      exact add_pos_of_pos_of_nonneg (hδ.trans hw) (Nat.cast_nonneg n)
    have hn := Complex.slitPlane_ne_zero (Or.inl h)
    have he := (((hasDerivAt_id w).add_const (n : ℂ)).fun_pow p).fun_inv (pow_ne_zero p hn)
    have heq : (-(p : ℂ) * (w + n) ^ (p - 1)) / (((w + n) ^ p) ^ 2) =
        -(p : ℂ) * ((w + n) ^ (p + 1))⁻¹ := by
      field_simp [hn]
      rw [mul_assoc, ← pow_add, ← pow_mul, show p - 1 + (p + 1) = p * 2 by omega]
    simp only [id_eq, mul_one] at he
    rwa [← neg_mul, heq] at he
  have hp' : 1 < p + 1 := by omega
  have hu := (summable_inv_power δ hp').mul_left ‖-(p : ℂ)‖
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖-(p : ℂ) * ((w + n) ^ (p + 1))⁻¹‖ ≤
        ‖-(p : ℂ)‖ * ((δ ^ (p + 1))⁻¹ * (((n : ℝ) + 1) ^ (p + 1))⁻¹) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inv_power_le hδ hδ' hw.le n _) (norm_nonneg _)
  have hs := (summable_inv_power δ hp).of_norm_bounded
    (fun n => norm_inv_power_le hδ hδ' hzU.le n p)
  simpa only [tsum_mul_left] using
    hasDerivAt_tsum_of_isPreconnected hu hU hU' hd hb hzU hs hzU

/-- BCF `PFeqG123`. The first three derivatives of digamma in the
right half-plane are the inverse-square, inverse-cube and inverse-fourth-power
series with their differentiation factors. -/
theorem bcf_digamma_derivatives {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (∑' n : ℕ, ((z + n) ^ 2)⁻¹) z ∧
    HasDerivAt (deriv Complex.digamma) (-2 * ∑' n : ℕ, ((z + n) ^ 3)⁻¹) z ∧
    HasDerivAt (deriv (deriv Complex.digamma)) (6 * ∑' n : ℕ, ((z + n) ^ 4)⁻¹) z := by
  -- Use the right-half-plane identity on a neighborhood at each differentiation.
  have hpos := rightHalfPlane_eventually hz
  have h₂ (w : ℂ) (hw : 0 < w.re) :
      HasDerivAt (deriv Complex.digamma) (-2 * ∑' n : ℕ, ((w + n) ^ 3)⁻¹) w := by
    have h := hasDerivAt_inv_power_sum (p := 2) (by decide) hw
    exact h.congr_of_eventuallyEq ((rightHalfPlane_eventually hw).mono
      (fun _ ht => (bcf_hasDerivAt_digamma ht).deriv))
  have h₃ := (hasDerivAt_inv_power_sum (p := 3) (by decide) hz).const_mul (-2 : ℂ)
  have h₃' : HasDerivAt (fun w : ℂ => -2 * ∑' n : ℕ, ((w + n) ^ 3)⁻¹)
      (6 * ∑' n : ℕ, ((z + n) ^ 4)⁻¹) z := by
    simpa only [Nat.cast_ofNat, ← mul_assoc, show (-2 : ℂ) * -3 = 6 by norm_num] using h₃
  exact ⟨bcf_hasDerivAt_digamma hz, h₂ z hz,
    h₃'.congr_of_eventuallyEq (hpos.mono (fun w hw => (h₂ w hw).deriv))⟩

private theorem logTaylor_four (x : ℂ) :
    Complex.logTaylor 4 x = x - x ^ 2 / 2 + x ^ 3 / 3 := by
  norm_num [Complex.logTaylor, Finset.sum_range_succ]
  ring

/-- BCF `PFeqG123` and `PFeq2.14`. After subtracting the linear and
quadratic terms at the positive saddle, the Gamma ratio is the exponential
of its cubic term plus a remainder bounded by a constant times
`‖w‖ ^ 4 / θ ^ 3`, uniformly for `‖w‖ ≤ θ / 2` and `θ ≥ 1`. -/
theorem bcf_gamma_saddle_remainder (θ : ℝ) (hθ : 1 ≤ θ) (w : ℂ) (hw : ‖w‖ ≤ θ / 2) :
    ∃ R : ℂ, ‖R‖ ≤ (2 / 3) * ‖w‖ ^ 4 / θ ^ 3 ∧
      Complex.Gamma ((θ : ℂ) + w) / Complex.Gamma θ *
        Complex.exp (-(Complex.digamma θ * w + deriv Complex.digamma θ * (w ^ 2 / 2))) =
      Complex.exp (-(∑' n : ℕ, (((θ : ℂ) + n) ^ 3)⁻¹) * (w ^ 3 / 3) + R) := by
  let a (n : ℕ) : ℝ := θ + n
  let v (n : ℕ) : ℂ := w / (a n : ℂ)
  let e (n : ℕ) := Complex.logTaylor 4 (v n) - Complex.log (1 + v n)
  have hθpos : 0 < θ := zero_lt_one.trans_le hθ
  have ha (n : ℕ) : 0 < a n := add_pos_of_pos_of_nonneg hθpos (Nat.cast_nonneg n)
  have hθw : 0 < ((θ : ℂ) + w).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    have h := (neg_le_neg (Complex.abs_re_le_norm w)).trans (neg_abs_le w.re)
    linarith only [h, hw, hθpos]
  have hv (n : ℕ) : ‖v n‖ ≤ 1 / 2 := by
    simp only [v, norm_div, Complex.norm_of_nonneg (ha n).le]
    apply (div_le_iff₀ (ha n)).mpr
    have h := Nat.cast_nonneg (α := ℝ) n
    dsimp only [a]
    linarith only [hw, h]
  -- The logarithm Taylor bound applies separately to each Euler factor.
  have he (n : ℕ) : ‖e n‖ ≤ (‖w‖ ^ 4 / 2) * ((a n) ^ 4)⁻¹ := by
    have hnorm := Complex.norm_log_sub_logTaylor_le 3 ((hv n).trans_lt (by norm_num))
    have hrecip : (1 - ‖v n‖)⁻¹ ≤ 2 := by
      apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
      linarith only [hv n]
    calc
      ‖e n‖ ≤ ‖v n‖ ^ 4 * (1 - ‖v n‖)⁻¹ / 4 := by
        simpa only [e, norm_sub_rev, show (3 : ℕ) + 1 = 4 by decide, Nat.cast_ofNat,
          show (3 : ℝ) + 1 = 4 by norm_num] using hnorm
      _ ≤ ‖v n‖ ^ 4 * 2 / 4 := by gcongr
      _ = _ := by
        simp only [v, norm_div, Complex.norm_of_nonneg (ha n).le, div_pow]
        ring
  have hsum (p : ℕ) (hp : 1 < p) : Summable (fun n => ((a n) ^ p)⁻¹) := by
    have hs := (bcf_phase_inverse_power_sum_bounds θ p hθpos (by exact_mod_cast hp)).1
    simpa only [a, Real.rpow_neg (ha _).le, Real.rpow_natCast] using hs
  have h₄ := (hsum 4 (by decide)).mul_left (‖w‖ ^ 4 / 2)
  have hEa := h₄.of_norm_bounded he
  refine ⟨∑' n, e n, ?_, ?_⟩
  · have hpower := (bcf_phase_inverse_power_sum_bounds θ 4 hθpos (by norm_num)).2.2
    have hbound : (∑' n, ((a n) ^ 4)⁻¹) ≤ (1 / 3) / θ ^ 3 + (θ ^ 4)⁻¹ := by
      rw [show (1 - (4 : ℝ)) = -3 by norm_num, Real.rpow_neg hθpos.le,
        Real.rpow_neg hθpos.le] at hpower
      have h3 : θ ^ (3 : ℝ) = θ ^ (3 : ℕ) := Real.rpow_natCast θ 3
      have h4 (t : ℝ) : t ^ (4 : ℝ) = t ^ (4 : ℕ) := Real.rpow_natCast t 4
      simpa only [a, Real.rpow_neg (ha _).le, h3, h4, div_eq_mul_inv,
        one_mul, mul_comm (3 : ℝ)⁻¹, show (4 : ℝ) - 1 = 3 by norm_num] using hpower
    have hmono : (θ ^ 4)⁻¹ ≤ (θ ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hθpos _) (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hθ)
    calc
      _ ≤ ∑' n, (‖w‖ ^ 4 / 2) * ((a n) ^ 4)⁻¹ := tsum_of_norm_bounded h₄.hasSum he
      _ ≤ (‖w‖ ^ 4 / 2) * ((1 / 3) / θ ^ 3 + (θ ^ 3)⁻¹) := by
        rw [tsum_mul_left]
        gcongr
        exact hbound.trans (by gcongr)
      _ = _ := by ring
  · have ht : 0 < (θ : ℂ).re := by simpa only [Complex.ofReal_re] using hθpos
    have hsumComplex (p : ℕ) (hp : 1 < p) :
        Summable (fun n : ℕ => ((((θ : ℂ) + n) ^ p))⁻¹) := by
      simpa only [a, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_pow,
        Complex.ofReal_inv, Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable (hsum p hp)
    have h₂ := hsumComplex 2 (by decide)
    have h₃ := hsumComplex 3 (by decide)
    have hcomp : Summable (fun n : ℕ => w * digammaSummand n θ) :=
      (bcf_digamma_series ht).1.mul_left w
    have hdiff (n : ℕ) :
        logGammaSummand n ((θ : ℂ) + w) - logGammaSummand n θ =
          (w * digammaSummand n θ + (w ^ 2 / 2) * (((θ : ℂ) + n) ^ 2)⁻¹) -
            (w ^ 3 / 3) * (((θ : ℂ) + n) ^ 3)⁻¹ + e n := by
      have ha' : (a n : ℂ) = (θ : ℂ) + n := by simp only [a, Complex.ofReal_add, Complex.ofReal_natCast]
      have hne : (a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha n).ne'
      have hv' : 1 + v n ≠ 0 := Complex.slitPlane_ne_zero
        (Complex.mem_slitPlane_of_norm_lt_one ((hv n).trans_lt (by norm_num)))
      have hlog : Complex.log ((θ : ℂ) + w + n) =
          Complex.log ((θ : ℂ) + n) + Complex.log (1 + v n) := by
        have hmul : (a n : ℂ) * (1 + v n) = (θ : ℂ) + w + n := by
          change (a n : ℂ) * (1 + w / (a n : ℂ)) = _
          rw [mul_add, mul_one, mul_div_cancel₀ _ hne, ha']
          ring
        rw [← hmul, Complex.log_ofReal_mul (ha n) hv', Complex.ofReal_log (ha n).le, ha']
      simp only [logGammaSummand, hlog, e, logTaylor_four, v, ha', digammaSummand,
        div_eq_mul_inv, ← inv_pow]
      ring
    -- Sum the factor expansions and cancel the saddle's linear and quadratic terms.
    have hs := tsum_congr (L := SummationFilter.unconditional ℕ) hdiff
    rw [(logGammaSeries_hasDerivAt hθw).1.tsum_sub (logGammaSeries_hasDerivAt ht).1,
      ((hcomp.add (h₂.mul_left _)).sub (h₃.mul_left _)).tsum_add hEa,
      (hcomp.add (h₂.mul_left _)).tsum_sub (h₃.mul_left _),
      hcomp.tsum_add (h₂.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left] at hs
    simp only [digammaSummand] at hs
    rw [gamma_eq_exp_logGammaSeries hθw, gamma_eq_exp_logGammaSeries ht,
      ← Complex.exp_sub, ← Complex.exp_add, (bcf_digamma_series ht).2,
      (bcf_digamma_derivatives ht).1.deriv]
    apply congrArg Complex.exp
    linear_combination hs

/-- BCF `PFPropBoundKPZ`, Case 2(b). On the part of a horizontal residue
segment in the open right half-plane, the real horizontal derivative of the
centered Gamma phase is bounded below at the heights of the circular arc.
See `bcf_arc_residue_phase_gain` for the corrected arc argument. -/
theorem bcf_arc_residue_phase_slope (θ x y : ℝ) (hθ : 4 ≤ θ)
    (hy : θ / 2 - 1 / 16 ≤ y ^ 2) (hyθ : |y| ≤ θ)
    (hx : Real.sqrt (θ ^ 2 - y ^ 2) ≤ x) (hx' : x ≤ θ + 1 / 2) (hxpos : 0 < x) :
    y ^ 2 / (48 * θ ^ 2) ≤
      (Complex.digamma ((x : ℂ) + (y : ℂ) * Complex.I)).re - (Complex.digamma θ).re +
        (θ - x) * (deriv Complex.digamma θ).re := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let F (n : ℕ) := digammaSummand n z - digammaSummand n θ +
    ((θ - x : ℝ) : ℂ) * (((θ : ℂ) + n) ^ 2)⁻¹
  have hθpos : 0 < θ := by linarith only [hθ]
  have hz : 0 < z.re := by
    simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero] using hxpos
  have ht : 0 < (θ : ℂ).re := by simpa only [Complex.ofReal_re] using hθpos
  have ht₁ : 1 ≤ (θ : ℂ).re := by rw [Complex.ofReal_re]; linarith only [hθ]
  have h₂ : Summable (fun n : ℕ => (((θ : ℂ) + n) ^ 2)⁻¹) :=
    (summable_inv_power 1 (by decide : 1 < 2)).of_norm_bounded
      (fun n => norm_inv_power_le one_pos le_rfl ht₁ n 2)
  obtain ⟨hS, hψ⟩ := bcf_digamma_series hz
  obtain ⟨hT, hψθ⟩ := bcf_digamma_series ht
  change Summable (fun n => digammaSummand n z) at hS
  change Summable (fun n => digammaSummand n θ) at hT
  have hF : Summable F := (hS.sub hT).add (h₂.mul_left _)
  -- Express the centered derivative as the real part of the combined series.
  have hphase : (Complex.digamma z).re - (Complex.digamma θ).re +
      (θ - x) * (deriv Complex.digamma θ).re = (∑' n, F n).re := by
    dsimp only [F]
    rw [hψ, hψθ, (bcf_digamma_derivatives ht).1.deriv, (hS.sub hT).tsum_add (h₂.mul_left _),
      hS.tsum_sub hT, tsum_mul_left]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, digammaSummand]
    ring
  have hFr (n : ℕ) : (F n).re =
      ((n : ℝ) + 2 * θ - x) / (θ + n) ^ 2 - (x + n) / ((x + n) ^ 2 + y ^ 2) := by
    have hn : (θ : ℂ) + n = ((θ + n : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_natCast]
    have hzinv : (z + (n : ℂ))⁻¹.re = (x + n) / ((x + n) ^ 2 + y ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply]
      simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, Complex.natCast_re, Complex.natCast_im,
        neg_zero, add_zero, zero_add, ← sq]
    simp only [F, digammaSummand, hn, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hzinv]
    have hne : θ + (n : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hθpos (Nat.cast_nonneg n)).ne'
    field_simp [hne]
    ring
  -- Sum the arc estimates and use the integral lower bound for the fourth powers.
  obtain ⟨hs, hl, _⟩ := bcf_phase_inverse_power_sum_bounds θ 4 hθpos (by norm_num)
  have hpow (t : ℝ) : t ^ (4 : ℝ) = t ^ (4 : ℕ) := Real.rpow_natCast t 4
  have hneg (n : ℕ) : (θ + n) ^ (-(4 : ℝ)) = (((θ + n) : ℝ) ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), hpow]
  have hs' : Summable (fun n : ℕ => (((θ + n) : ℝ) ^ 4)⁻¹) := hs.congr hneg
  have hl' : (θ ^ (3 : ℕ))⁻¹ / 3 ≤ ∑' n : ℕ, (((θ + n) : ℝ) ^ 4)⁻¹ := by
    rw [show (1 - (4 : ℝ)) = -3 by norm_num, Real.rpow_neg hθpos.le,
      show θ ^ (3 : ℝ) = θ ^ (3 : ℕ) from Real.rpow_natCast θ 3,
      show (4 : ℝ) - 1 = 3 by norm_num] at hl
    simpa only [hneg] using hl
  rw [hphase, Complex.re_tsum hF]
  calc
    _ = (θ * y ^ 2 / 16) * ((θ ^ 3)⁻¹ / 3) := by
      field_simp [hθpos.ne']
      ring
    _ ≤ (θ * y ^ 2 / 16) * ∑' n : ℕ, (((θ + n) : ℝ) ^ 4)⁻¹ := by gcongr
    _ ≤ _ := by
      rw [← tsum_mul_left]
      refine (hs'.mul_left _).tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hF)
      rw [hFr, ← div_eq_mul_inv, ← div_mul_eq_div_div]
      exact bcf_arc_residue_slope_summand θ x y hθ hy hyθ hx hx' n

/-- BCF `PFPropBoundKPZ`, Case 2(b). The centered real phase increases
along a horizontal residue segment from the circular arc in the positive
half-plane, with a quantitative lower bound proportional to its length.
This replaces the arc use of `PFeq2.40` and `PFlemLargeThetaPoles` under
the 2026-12-18 replacement-derivations ruling. The unscaled arc starts at
`sqrt (θ² - y²)` and a pole shifts it by `k`; in normalized coordinates
these become `sqrt (1 - Y²) - 1` and `k/θ`. At fixed height, the centered
phase differs from the printed phase `g(x,y)` by a constant. This estimate
covers the portion of the horizontal segment with positive real part. -/
theorem bcf_arc_residue_phase_gain (θ x₀ x₁ y : ℝ) (hθ : 4 ≤ θ)
    (hy : θ / 2 - 1 / 16 ≤ y ^ 2) (hyθ : |y| ≤ θ)
    (hx₀ : Real.sqrt (θ ^ 2 - y ^ 2) ≤ x₀) (hx₀pos : 0 < x₀)
    (hx₁ : x₁ ≤ θ + 1 / 2) (hxx : x₀ ≤ x₁) :
    let κ := (deriv Complex.digamma θ).re
    let ψ := (Complex.digamma θ).re
    let f := fun x : ℝ => Real.log ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ -
      κ / 2 * (x - θ) ^ 2 - ψ * x
    y ^ 2 / (48 * θ ^ 2) * (x₁ - x₀) ≤ f x₁ - f x₀ := by
  intro κ ψ f
  -- Differentiate the real part of the local logarithm of Gamma on the segment.
  have hd (t : ℝ) (ht : t ∈ Icc x₀ x₁) :
      HasDerivAt f ((Complex.digamma ((t : ℂ) + (y : ℂ) * Complex.I)).re - ψ +
        (θ - t) * κ) t := by
    let z (u : ℂ) := u + (y : ℂ) * Complex.I
    have hpos {u : ℝ} (hu : 0 < u) : 0 < (z u).re := by
      simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero] using hu
    have ht' := hx₀pos.trans_le ht.1
    have hs := ((logGammaSeries_hasDerivAt (hpos ht')).2.2.add
      (((hasDerivAt_id (z t)).sub_const 1).const_mul (-(Real.eulerMascheroniConstant : ℂ))))
    have hc := (hs.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const ((y : ℂ) * Complex.I))).real_of_complex
    have he : ∀ᶠ u : ℝ in 𝓝 t, Real.log ‖Complex.Gamma (z u)‖ =
        ((∑' n, logGammaSummand n (z u)) + -(Real.eulerMascheroniConstant : ℂ) * (z u - 1)).re :=
      (show ∀ᶠ u : ℝ in 𝓝 t, 0 < u from isOpen_Ioi.mem_nhds ht').mono fun u hu => by
        rw [gamma_eq_exp_logGammaSeries (hpos hu), Complex.norm_exp, Real.log_exp, add_comm]
    have hlog : HasDerivAt (fun u : ℝ => Real.log ‖Complex.Gamma (z u)‖)
        (Complex.digamma (z t)).re t := by
      rw [(bcf_digamma_series (hpos ht')).2]
      simpa only [mul_one, add_comm (-(Real.eulerMascheroniConstant : ℂ)), digammaSummand] using
        hc.congr_of_eventuallyEq he
    convert (hlog.sub (((hasDerivAt_id t).sub_const θ).fun_pow 2 |>.const_mul (κ / 2))).sub
      ((hasDerivAt_id t).const_mul ψ) using 1
    · rfl
    · simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, z]
      ring
  -- Apply the slope bound from the arc to the translated point.
  refine convex_Icc x₀ x₁ |>.mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    x₀ ⟨le_rfl, hxx⟩ x₁ ⟨hxx, le_rfl⟩ hxx
  intro x hx
  have h : x ∈ Icc x₀ x₁ := interior_subset hx
  rw [(hd x h).deriv]
  exact bcf_arc_residue_phase_slope θ x y hθ hy hyθ (hx₀.trans h.1) (h.2.trans hx₁)
    (hx₀pos.trans_le h.1)

end
end KPZErgodicity.GridTail
end
