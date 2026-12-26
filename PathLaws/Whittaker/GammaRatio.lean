module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.Whittaker

noncomputable section

private def scaledBetaIntegrand (L : ℝ) (z : ℂ) : ℝ → ℂ :=
  (Ioo 0 L).indicator fun u => ↑((1 - u / L) ^ (L - 1) : ℝ) * (u : ℂ) ^ (z - 1)

private lemma tendsto_beta_weight {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L : ℝ => (1 - u / L) ^ (L - 1)) atTop (𝓝 (Real.exp (-u))) := by
  have hinv : Tendsto (fun L : ℝ => u / L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul u
  have hbase : Tendsto (fun L : ℝ => 1 - u / L) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  -- Use the exponential limit at exponent L and divide by the base to obtain L - 1.
  have hpow : Tendsto (fun L : ℝ => (1 - u / L) ^ L) atTop (𝓝 (Real.exp (-u))) := by
    simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_rpow_exp (-u)
  have hquot := hpow.div hbase one_ne_zero
  simp only [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop u] with L hL
  rw [Real.rpow_sub (sub_pos.mpr ((div_lt_one (hu.trans hL)).mpr hL)), Real.rpow_one, Pi.div_apply]

private lemma beta_weight_le {L u : ℝ} (hL : 2 ≤ L) (hu : u ∈ Ioo 0 L) :
    (1 - u / L) ^ (L - 1) ≤ Real.exp (-(1 / 2) * u) := by
  have hL' : 0 < L := by linarith
  have hu' : 0 < 1 - u / L := sub_pos.mpr ((div_lt_one hL').mpr hu.2)
  -- The logarithm estimate and L ≥ 2 give the exponential cutoff e^(-u/2).
  have hlog : Real.log (1 - u / L) ≤ -(u / L) := by
    linarith only [Real.log_le_sub_one_of_pos hu']
  rw [Real.rpow_def_of_pos hu', Real.exp_le_exp]
  calc
    Real.log (1 - u / L) * (L - 1) ≤ -(u / L) * (L - 1) :=
      mul_le_mul_of_nonneg_right hlog (by linarith)
    _ ≤ -(1 / 2) * u := by
      rw [← neg_div, div_mul_eq_mul_div, div_le_iff₀ hL']
      nlinarith only [mul_nonneg hu.1.le (show 0 ≤ L - 2 by linarith)]

private lemma scaledBetaIntegrand_bound {L a b u : ℝ} {z : ℂ} (hL : 2 ≤ L)
    (ha : a ≤ z.re) (hb : z.re ≤ b) (hu : 0 < u) :
    ‖scaledBetaIntegrand L z u‖ ≤
      u ^ (a - 1) * Real.exp (-(1 / 2) * u) + u ^ (b - 1) * Real.exp (-(1 / 2) * u) := by
  by_cases hmem : u ∈ Ioo 0 L
  · have hbase : 0 ≤ 1 - u / L := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hmem.2.le)
    rw [scaledBetaIntegrand, indicator_of_mem hmem, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg hbase _), norm_cpow_eq_rpow_re_of_pos hu,
      sub_re, one_re, ← add_mul]
    -- The lower endpoint controls u ≤ 1 and the upper endpoint controls u ≥ 1.
    have hp : u ^ (z.re - 1) ≤ u ^ (a - 1) + u ^ (b - 1) := by
      rcases le_total u 1 with h | h
      · exact (Real.rpow_le_rpow_of_exponent_ge hu h (sub_le_sub_right ha 1)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hb 1)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hu.le _))
    calc
      _ ≤ Real.exp (-(1 / 2) * u) * (u ^ (a - 1) + u ^ (b - 1)) :=
        mul_le_mul (beta_weight_le hL hmem) hp (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  · rw [scaledBetaIntegrand, indicator_of_notMem hmem, norm_zero]
    positivity

private lemma scaledBetaIntegrand_measurable (L : ℝ) (z : ℂ) :
    AEStronglyMeasurable (scaledBetaIntegrand L z) (volume.restrict (Ioi 0)) := by
  apply Measurable.aestronglyMeasurable
  unfold scaledBetaIntegrand
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

private lemma beta_majorant_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ =>
      u ^ (a - 1) * Real.exp (-(1 / 2) * u) + u ^ (b - 1) * Real.exp (-(1 / 2) * u)) (Ioi 0) := by
  have hpower (c : ℝ) (hc : 0 < c) :
      IntegrableOn (fun u : ℝ => u ^ (c - 1) * Real.exp (-(1 / 2) * u)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c - 1)
        (b := 1 / 2) (by linarith) one_pos one_half_pos)
  exact (hpower a ha).add (hpower b hb)

private lemma scaledBetaIntegrand_integral {L : ℝ} {z : ℂ} (hL : 2 ≤ L) (hz : 0 < z.re) :
    IntegrableOn (scaledBetaIntegrand L z) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), scaledBetaIntegrand L z u) =
        (L : ℂ) ^ z * betaIntegral z L := by
  have hInt := (beta_majorant_integrable hz hz).mono' (scaledBetaIntegrand_measurable L z)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ hu => scaledBetaIntegrand_bound hL le_rfl le_rfl hu))
  refine ⟨hInt, ?_⟩
  have hpos : 0 < L := by linarith
  have hn : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  -- Rescale the beta integral and move the constant power of L outside it.
  have hfactor : (L : ℂ) ^ (-(L - 1 : ℂ)) * (L : ℂ) ^ (z + L - 1) = (L : ℂ) ^ z := by
    rw [← cpow_add _ _ hn]
    congr 1
    ring
  have hsub : Ioo 0 L ⊆ Ioi 0 := fun _ hu => hu.1
  rw [scaledBetaIntegrand, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub,
    ← hfactor, mul_assoc, ← betaIntegral_scaled z (L : ℂ) hpos,
    intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hbase : 0 ≤ 1 - u / L := sub_nonneg.mpr ((div_le_one hpos).mpr hu.2.le)
  have heq : (L : ℂ) - u = (L : ℂ) * ↑(1 - u / L) := by
    rw [ofReal_sub, ofReal_one, ofReal_div, mul_sub, mul_one, mul_div_cancel₀ _ hn]
  rw [heq, mul_cpow_ofReal_nonneg hpos.le hbase, ofReal_cpow hbase]
  simp only [ofReal_sub, ofReal_one, ofReal_div]
  symm
  calc
    _ = ((L : ℂ) ^ (-(L - 1 : ℂ)) * (L : ℂ) ^ (L - 1 : ℂ)) *
        ((1 - (u : ℂ) / L) ^ (L - 1 : ℂ) * (u : ℂ) ^ (z - 1)) := by ring
    _ = _ := by rw [← cpow_add _ _ hn, neg_add_cancel, cpow_zero, one_mul]

private lemma tendsto_gamma_ratio_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun p : ℝ × ℂ => Gamma ((p.1 : ℂ) + p.2) / (Gamma p.1 * (p.1 : ℂ) ^ p.2))
      (atTop ×ˢ 𝓝 w) (𝓝 1) := by
  let a := w.re / 2
  let b := w.re + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let bound : ℝ → ℝ := fun u =>
    u ^ (a - 1) * Real.exp (-(1 / 2) * u) + u ^ (b - 1) * Real.exp (-(1 / 2) * u)
  -- The real parts stay in a positive strip, giving one integrable majorant.
  have hmajorant : IntegrableOn bound (Ioi 0) := beta_majorant_integrable ha hb
  have hstrip : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 w, 2 ≤ p.1 ∧ a ≤ p.2.re ∧ p.2.re ≤ b := by
    refine eventually_prod_iff.mpr ⟨(2 ≤ ·), eventually_ge_atTop 2,
      (fun z => a ≤ z.re ∧ z.re ≤ b), ?_, fun {_} hL {_} hz => ⟨hL, hz⟩⟩
    have hIcc : Icc a b ∈ 𝓝 w.re := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    exact continuous_re.continuousAt.eventually hIcc
  have hbound (L : ℝ) (z : ℂ) (hL : 2 ≤ L) (haz : a ≤ z.re) (hbz : z.re ≤ b) :
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖scaledBetaIntegrand L z u‖ ≤ bound u :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ hu => scaledBetaIntegrand_bound hL haz hbz hu)
  -- For each positive integration variable the rescaled beta weight tends to the Euler weight.
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun p : ℝ × ℂ => scaledBetaIntegrand p.1 p.2 u)
        (atTop ×ˢ 𝓝 w) (𝓝 (↑(Real.exp (-u)) * (u : ℂ) ^ (w - 1))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hpow : ContinuousAt (fun z : ℂ => (u : ℂ) ^ (z - 1)) w := by
      exact (continuousAt_const_cpow (ofReal_ne_zero.mpr hu.ne')).comp
        (continuous_sub_right (1 : ℂ)).continuousAt
    have ht := ((continuous_ofReal.continuousAt.tendsto.comp (tendsto_beta_weight hu)).comp
      (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 w) atTop)).mul
      (hpow.tendsto.comp tendsto_snd)
    refine ht.congr' ?_
    have hlarge : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 w, u < p.1 :=
      tendsto_fst.eventually (eventually_gt_atTop u)
    filter_upwards [hlarge] with p hp
    simp only [scaledBetaIntegrand, indicator_of_mem (show u ∈ Ioo 0 p.1 from ⟨hu, hp⟩),
      Function.comp_apply]
  -- Dominated convergence with both parameters varying yields local uniformity.
  have hintegral := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun p : ℝ × ℂ => scaledBetaIntegrand_measurable p.1 p.2)
    (hstrip.mono fun p hp => hbound p.1 p.2 hp.1 hp.2.1 hp.2.2) hmajorant hpoint
  rw [← GammaIntegral, ← Gamma_eq_integral hw] at hintegral
  have hgamma : Tendsto (fun p : ℝ × ℂ => Gamma p.2) (atTop ×ˢ 𝓝 w) (𝓝 (Gamma w)) :=
    (continuousAt_Gamma w (fun n h => by
      have hre := congrArg Complex.re h
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n])).tendsto.comp tendsto_snd
  have hne := Gamma_ne_zero_of_re_pos hw
  have hratio := hgamma.div hintegral hne
  rw [div_self hne] at hratio
  -- Divide the beta-Gamma identity by the nonzero factors in the positive half-plane.
  refine hratio.congr' ?_
  filter_upwards [hstrip] with p hp
  have hL : 0 < p.1 := by linarith [hp.1]
  have hz : 0 < p.2.re := ha.trans_le hp.2.1
  have hsum : 0 < (p.2 + (p.1 : ℂ)).re := by simpa only [add_re, ofReal_re] using add_pos hz hL
  simp only [Pi.div_apply]
  rw [(scaledBetaIntegrand_integral hp.1 hz).2,
    betaIntegral_eq_Gamma_mul_div p.2 p.1 hz hL, add_comm p.2]
  have hpow_ne : (p.1 : ℂ) ^ p.2 ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr hL.ne'))
  have hG := Gamma_ne_zero_of_re_pos hz
  have hGL := Gamma_ne_zero_of_re_pos (show 0 < (p.1 : ℂ).re from hL)
  have hGS := Gamma_ne_zero_of_re_pos hsum
  rw [add_comm p.2] at hGS
  field_simp

private def gammaRatio (L : ℝ) (z : ℂ) : ℂ :=
  Gamma ((L : ℂ) + z) / (Gamma L * (L : ℂ) ^ z)

private lemma gammaRatio_add_one {L : ℝ} {z : ℂ} (hL : 0 < L)
    (hz : 0 < ((L : ℂ) + z).re) :
    gammaRatio L z = gammaRatio L (z + 1) / (1 + z / (L : ℂ)) := by
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hz0 : (L : ℂ) + z ≠ 0 := by
    intro h
    rw [h, zero_re] at hz
    exact lt_irrefl 0 hz
  have hpow : (L : ℂ) ^ z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hL0)
  have hGamma : Gamma (L : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos hL
  rw [gammaRatio, gammaRatio, ← add_assoc, Gamma_add_one _ hz0, cpow_add _ _ hL0, cpow_one,
    add_div' _ _ _ hL0, one_mul]
  field_simp

private lemma tendsto_gammaRatio (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => gammaRatio p.1 p.2) (atTop ×ˢ 𝓝 w) (𝓝 1) := by
  suffices ∀ (n : ℕ) (z : ℂ), -(n : ℝ) < z.re →
      Tendsto (fun p : ℝ × ℂ => gammaRatio p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 1) by
    obtain ⟨n, hn⟩ := exists_nat_gt (-w.re)
    exact this n w (by linarith)
  intro n
  induction n with
  | zero =>
    intro z hz
    exact tendsto_gamma_ratio_of_re_pos (by simpa only [Nat.cast_zero, neg_zero] using hz)
  | succ n ih =>
    intro z hz
    -- Use recurrence to transfer convergence from the half-plane one unit to the right.
    have hz' : -(n : ℝ) < (z + 1).re := by
      rw [Nat.cast_succ] at hz
      rw [add_re, one_re]
      linarith
    have hshift := (ih (z + 1) hz').comp
      ((tendsto_id (x := (atTop : Filter ℝ))).prodMap
        ((continuous_add_const (1 : ℂ)).continuousAt (x := z)).tendsto)
    have hinv : Tendsto (fun p : ℝ × ℂ => (p.1 : ℂ)⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
        (continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero (𝕜 := ℝ))).comp
            (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 z) atTop)
    have hfactor : Tendsto (fun p : ℝ × ℂ => 1 + p.2 / (p.1 : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 1) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        (tendsto_snd.mul hinv).const_add 1
    have hratio := hshift.div hfactor one_ne_zero
    rw [div_one] at hratio
    refine hratio.congr' ?_
    have hlarge : ∀ᶠ p : ℝ × ℂ in atTop ×ˢ 𝓝 z, max 0 (1 - z.re) < p.1 ∧ z.re - 1 < p.2.re :=
      eventually_prod_iff.mpr ⟨(max 0 (1 - z.re) < ·), eventually_gt_atTop _,
        (fun w => z.re - 1 < w.re),
        continuous_re.continuousAt.eventually (Ioi_mem_nhds (by linarith)),
        fun {_} hL {_} hz => ⟨hL, hz⟩⟩
    filter_upwards [hlarge] with p hp
    exact (gammaRatio_add_one ((le_max_left _ _).trans_lt hp.1)
      (by simp only [add_re, ofReal_re]; linarith [(le_max_right 0 (1 - z.re)).trans_lt hp.1,
        hp.2])).symm

private lemma gammaRatio_eventually_differentiableOn (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (gammaRatio L) {z | -(n : ℝ) < z.re} := by
  filter_upwards [eventually_gt_atTop (n : ℝ)] with L hL
  have hpos : 0 < L := (Nat.cast_nonneg n).trans_lt hL
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  intro z hz
  have hsum : 0 < ((L : ℂ) + z).re := by
    simp only [mem_ofPred_eq] at hz
    simp only [add_re, ofReal_re]
    linarith
  have hGamma := differentiableAt_Gamma ((L : ℂ) + z) (fun m h => by
    have hre := congrArg Complex.re h
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hden : DifferentiableAt ℂ (fun z : ℂ => Gamma (L : ℂ) * (L : ℂ) ^ z) z :=
    (differentiableAt_id.const_cpow (Or.inl hL0)).const_mul _
  have hden_ne : Gamma (L : ℂ) * (L : ℂ) ^ z ≠ 0 :=
    mul_ne_zero (Gamma_ne_zero_of_re_pos hpos) (cpow_ne_zero_iff.mpr (Or.inl hL0))
  exact ((hGamma.comp z (differentiableAt_id.const_add (L : ℂ))).div hden
    hden_ne).differentiableWithinAt

/-- Locally uniform Gamma-ratio convergence with derivatives, Astra (9). -/
theorem gamma_ratio_locally_uniform (k : ℕ) :
    TendstoLocallyUniformly
      (fun L : ℝ => iteratedDeriv k (fun z : ℂ =>
        Complex.Gamma ((L : ℂ) + z) / (Complex.Gamma L * (L : ℂ)^z)))
      (iteratedDeriv k (fun _ : ℂ => (1 : ℂ))) atTop := by
  change TendstoLocallyUniformly (fun L => iteratedDeriv k (gammaRatio L))
    (iteratedDeriv k (fun _ : ℂ => (1 : ℂ))) atTop
  let U : ℕ → Set ℂ := fun n => {z | -(n : ℝ) < z.re}
  have hopen (n : ℕ) : IsOpen (U n) := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hcover : (⋃ n, U n) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
    exact mem_iUnion.mpr ⟨n, by change -(n : ℝ) < z.re; linarith⟩
  rw [← tendstoLocallyUniformlyOn_univ, ← hcover]
  apply tendstoLocallyUniformlyOn_iUnion hopen
  intro n
  -- On each fixed half-plane the ratios are eventually holomorphic; apply Cauchy's theorem
  -- on locally uniform limits to each successive derivative.
  have hdiff (j : ℕ) :
      ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (iteratedDeriv j (gammaRatio L)) (U n) := by
    filter_upwards [gammaRatio_eventually_differentiableOn n] with L hL
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hL
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv (hopen n)
  induction k with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      (tendstoLocallyUniformly_iff_filter.mpr fun z =>
        tendsto_prod_filter_iff.mp (tendsto_gammaRatio z)).tendstoLocallyUniformlyOn (s := U n)
  | succ k ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv (hdiff k) (hopen n)

/-- The Euler-integral majorant for the normalized remote Gamma factors, Astra §6. -/
theorem gamma_norm_real_shift (L v : ℝ) (hL : 0 < L) :
    ‖Complex.Gamma ((L : ℂ) + Complex.I * v)‖ ≤ ‖Complex.Gamma L‖ := by
  have hre : ((L : ℂ) + I * (v : ℂ)).re = L := by simp [mul_re]
  have hpos : 0 < ((L : ℂ) + I * (v : ℂ)).re := hre.symm ▸ hL
  -- The modulus of the Euler integrand depends only on the real part of its parameter.
  rw [Gamma_eq_integral hpos, GammaIntegral, Gamma_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hL), Real.Gamma_eq_integral hL]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hL)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, hre]

end

end PathLaws.Whittaker
