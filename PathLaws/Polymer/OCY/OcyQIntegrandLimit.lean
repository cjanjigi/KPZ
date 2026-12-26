module

public import PathLaws.Polymer.OCY.OcyQGammaProductLimit

@[expose] public section

open Filter Set
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY


private theorem bcf_q_factor_rescaled_tendsto {α : Type*} {l : Filter α}
    {e : α → ℝ} {z : α → ℂ} {v : ℂ}
    (he : Tendsto e l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun t => (1 - Complex.exp (-(e t : ℂ) * z t)) / (e t : ℂ)) l (𝓝 v) := by
  let B := ‖v‖ + 1
  let F := fun t => (1 - Complex.exp (-(e t : ℂ) * z t)) / (e t : ℂ)
  have he₀ : Tendsto e l (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  have hep : ∀ᶠ t in l, 0 < e t := he.eventually self_mem_nhdsWithin
  have hB : ∀ᶠ t in l, ‖z t‖ ≤ B :=
    (hz.norm.eventually (eventually_le_nhds (show ‖v‖ < B by dsimp only [B]; linarith)))
  have hSmall : ∀ᶠ t in l, e t * B ≤ 1 := by
    have h := he₀.mul_const B
    rw [zero_mul] at h
    exact h.eventually (eventually_le_nhds zero_lt_one)
  -- Control the rescaled exponential remainder by the quadratic Taylor bound.
  have hpoly : Tendsto (fun t => ‖F t - z t‖) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t => e t * B ^ 2) l (𝓝 0) by simpa only [zero_mul] using he₀.mul_const (B ^ 2))
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hep, hB, hSmall] with t ht hb hs
    let u := -(e t : ℂ) * z t
    have hnorm : ‖u‖ = e t * ‖z t‖ := by
      simp only [u, norm_mul, norm_neg, Complex.norm_of_nonneg ht.le]
    have hu : ‖u‖ ≤ 1 := hnorm ▸ (mul_le_mul_of_nonneg_left hb ht.le).trans hs
    have hEq : F t - z t = -(Complex.exp u - 1 - u) / (e t : ℂ) := by
      dsimp only [F, u]
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
      ring
    rw [hEq, norm_div, norm_neg, Complex.norm_of_nonneg ht.le]
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ ‖u‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hu
      _ ≤ (e t * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm ▸ mul_le_mul_of_nonneg_left hb ht.le) 2
      _ = _ := by ring
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mpr (show
    Tendsto (fun t => ‖(F t - z t) - 0‖) l (𝓝 0) by simpa only [sub_zero] using hpoly)
  simpa only [F, zero_add, sub_add_cancel] using hzero.add hz
private theorem bcf_q_exp_cubic_remainder {α : Type*} {l : Filter α} {e : α → PositiveTime}
    {z : α → ℂ} {v : ℂ} (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun t =>
      let ε := ((e t).1 : ℂ)
      (Complex.exp (-(ε * z t)) - (1 - ε * z t + ε ^ 2 * (z t) ^ 2 / 2)) / ε ^ 2)
      l (𝓝 0) := by
  let B := ‖v‖ + 1
  let e₀ := fun t => (e t).1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he₀ : Tendsto e₀ l (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  have hzb : ∀ᶠ t in l, ‖z t‖ ≤ B := hz.norm.eventually
    (eventually_le_nhds (by dsimp only [B]; linarith))
  have heb : ∀ᶠ t in l, e₀ t * B ≤ 1 := by
    have H := he₀.mul_const B
    rw [zero_mul] at H
    exact H.eventually (eventually_le_nhds zero_lt_one)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero]
  have H := (he₀.mul_const (B ^ 3 * Real.exp 1))
  rw [zero_mul] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hzb, heb] with t ht hbt
  let ε := (e₀ t : ℂ)
  let y := -(ε * z t)
  have hε : 0 < e₀ t := (e t).2
  have hN : ‖y‖ = e₀ t * ‖z t‖ := by
    simp only [y, norm_neg, norm_mul, ε, Complex.norm_of_nonneg hε.le]
  have hy : ‖y‖ ≤ e₀ t * B := by rw [hN]; exact mul_le_mul_of_nonneg_left ht hε.le
  have hT : (∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℂ)) =
      1 - ε * z t + ε ^ 2 * (z t) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, y]
    ring
  change ‖(Complex.exp y - _) / ε ^ 2‖ ≤ _
  rw [norm_div, norm_pow, show ‖ε‖ = e₀ t from Complex.norm_of_nonneg hε.le]
  apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
  calc
    _ ≤ ‖y‖ ^ 3 * Real.exp ‖y‖ := by rw [← hT]; exact Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3
    _ ≤ (e₀ t * B) ^ 3 * Real.exp 1 := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hy _) (Real.exp_le_exp.mpr (hy.trans hbt))
      (Real.exp_pos _).le (pow_nonneg (mul_nonneg hε.le hB) _)
    _ = _ := by ring

/-- When the inner and outer points vary, the centered phase of
BCF `pwlimits4` still converges to its classical quadratic value. -/
theorem bcf_q_centered_phase_tendsto {α : Type*} {l : Filter α} {e : α → PositiveTime}
    {z s : α → ℂ} {v a : ℂ} (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 v)) (hs : Tendsto s l (𝓝 a)) (τ : PositiveTime) :
    Tendsto (fun t => let ε := ((e t).1 : ℂ)
      Complex.exp ((τ.1 : ℂ) * (ε⁻¹ * s t + (ε ^ 2)⁻¹ * Complex.exp (-(ε * z t)) *
        (Complex.exp (-(ε * s t)) - 1)))) l
      (𝓝 (Complex.exp ((τ.1 : ℂ) * (v * a + a ^ 2 / 2)))) := by
  -- Subtract the two quadratic Taylor expansions and exponentiate the limit.
  have hR := (bcf_q_exp_cubic_remainder he (hz.add hs)).sub (bcf_q_exp_cubic_remainder he hz)
  have hP := (hz.mul hs).add ((hs.pow 2).div_const (2 : ℂ))
  have h := Complex.continuous_exp.continuousAt.tendsto.comp ((hR.add hP).const_mul (τ.1 : ℂ))
  simp only [sub_self, zero_add] at h
  refine h.congr fun t => ?_
  let ε := ((e t).1 : ℂ)
  have hn : ε ≠ 0 := Complex.ofReal_ne_zero.mpr (e t).2.ne'
  apply congrArg Complex.exp
  change (τ.1 : ℂ) * (((Complex.exp (-(ε * (z t + s t))) - _) / ε ^ 2 -
    (Complex.exp (-(ε * z t)) - _) / ε ^ 2) + (z t * s t + s t ^ 2 / 2)) =
      (τ.1 : ℂ) * (ε⁻¹ * s t + (ε ^ 2)⁻¹ * Complex.exp (-(ε * z t)) *
        (Complex.exp (-(ε * s t)) - 1))
  rw [mul_add ε, neg_add, Complex.exp_add]
  field_simp [hn]
  ring

/-- The divided difference in BCF `pwlimits2` converges jointly
away from the limiting Cauchy pole. -/
theorem bcf_q_centered_jacobian_tendsto {α : Type*} {l : Filter α} {e : α → PositiveTime}
    {z z' s : α → ℂ} {v v' a : ℂ} (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 v)) (hz' : Tendsto z' l (𝓝 v')) (hs : Tendsto s l (𝓝 a))
    (hp : v + a - v' ≠ 0) :
    Tendsto (fun t => let ε := ((e t).1 : ℂ)
      Complex.exp (-(ε * z t)) * -ε /
        (Complex.exp (-(ε * (z t + s t))) - Complex.exp (-(ε * z' t)))) l (𝓝 (1 / (v + a - v'))) := by
  have he₀ : Tendsto (fun t => ((e t).1 : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (he.mono_right nhdsWithin_le_nhds)
  have hN := Complex.continuous_exp.continuousAt.tendsto.comp (he₀.mul hz).neg
  simp only [zero_mul, neg_zero, Complex.exp_zero] at hN
  -- The two rescaled exponential differences converge to the Cauchy gap.
  have hD := (bcf_q_factor_rescaled_tendsto he (hz.add hs)).sub
    (bcf_q_factor_rescaled_tendsto he hz')
  refine (hN.div hD hp).congr fun t => ?_
  let ε := ((e t).1 : ℂ)
  let A := Complex.exp (-(ε * (z t + s t)))
  let B := Complex.exp (-(ε * z' t))
  simp only [Pi.div_apply, Function.comp_def, neg_mul]
  change Complex.exp (-(ε * z t)) / ((1 - A) / ε - (1 - B) / ε) =
    Complex.exp (-(ε * z t)) * -ε / (A - B)
  rw [← sub_div, show 1 - A - (1 - B) = -(A - B) by ring, neg_div, div_neg,
    div_div_eq_mul_div]
  ring

/-- The argument factor of BCF `pwlimits1` converges jointly
when the inner exponent varies. -/
theorem bcf_q_centered_argument_tendsto {α : Type*} {l : Filter α} {e : α → PositiveTime}
    {s : α → ℂ} {a : ℂ} (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0))
    (hs : Tendsto s l (𝓝 a)) (N : ℕ) (u : PositiveTime) :
    Tendsto (fun t => Complex.exp
      ((Real.log (((e t).1 / (1 - (qWhittakerQ (e t)).1)) ^ (N + 1) * u.1) : ℂ) * s t))
      l (𝓝 (Complex.exp ((Real.log u.1 : ℂ) * a))) := by
  -- The normalization ε / (1 - q) tends to one.
  have h₀ := bcf_q_factor_rescaled_tendsto he (tendsto_const_nhds (x := (1 : ℂ)))
  have h₁ : Tendsto (fun t => (1 - (qWhittakerQ (e t)).1) / (e t).1) l (𝓝 1) := by
    have hreal := Complex.continuous_re.continuousAt.tendsto.comp h₀
    have H : Tendsto (fun t => ((1 - Complex.exp (-((e t).1 : ℂ) * 1)) / ((e t).1 : ℂ)).re)
        l (𝓝 1) := by simpa only [Function.comp_def, Complex.one_re] using hreal
    refine H.congr fun t => ?_
    rw [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rfl
  have h₂ : Tendsto (fun t => (e t).1 / (1 - (qWhittakerQ (e t)).1)) l (𝓝 1) := by
    simpa only [inv_one, inv_div] using h₁.inv₀ one_ne_zero
  have h₃ := ((h₂.pow (N + 1)).mul_const u.1)
  simp only [one_pow, one_mul] at h₃
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log u.2.ne').tendsto.comp h₃))).mul hs)


private theorem bcf_q_argument_centering_eq (N : ℕ) (τ ε u : PositiveTime) (s : ℂ) :
    let q := qWhittakerQ ε
    let d := 1 - q.1
    Complex.exp ((Real.log (-(bcfQScaledZeta N τ ε u).1) : ℂ) * s) =
      Complex.exp ((Real.log ((ε.1 / d) ^ (N + 1) * u.1) : ℂ) * s) *
        Complex.exp (((τ.1 / ε.1 : ℝ) : ℂ) * s) *
        (((d : ℂ) ^ s) ^ (N + 1)) := by
  intro q d
  have hd : 0 < d := sub_pos.mpr q.2.2
  have hn : 0 < (ε.1 / d) ^ (N + 1) * u.1 := mul_pos (pow_pos (div_pos ε.2 hd) _) u.2
  have he : -(bcfQScaledZeta N τ ε u).1 =
      ((ε.1 / d) ^ (N + 1) * u.1) * Real.exp (τ.1 / ε.1) * d ^ (N + 1) := by
    simp only [bcfQScaledZeta, qWhittakerZeta, neg_neg, div_pow]
    field_simp [pow_ne_zero (N + 1) hd.ne']
  rw [he, Real.log_mul (mul_pos hn (Real.exp_pos _)).ne' (pow_pos hd _).ne',
    Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'),
    ← Complex.exp_nat_mul, ← Complex.ofReal_log hd.le, mul_assoc]
  simp only [mul_assoc]

/-- BCF `pwlimits1` through `pwlimits4` give joint convergence of
the Mellin–Barnes integrand when its complex points and tangents vary
and their limits avoid the Mellin, Gamma, and Cauchy poles. -/
theorem bcf_q_fixed_kernel_integrand_joint_tendsto
    {α : Type*} {l : Filter α} [l.NeBot] {e : α → PositiveTime}
    {z z' : α → ℂ} {R d t : α → ℝ} {v v' : ℂ} {S Δ T : ℝ}
    (he : Tendsto (fun a => (e a).1) l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 v)) (hz' : Tendsto z' l (𝓝 v'))
    (hP : Tendsto (fun a => mellinBarnesLine (R a) (d a) (t a))
      l (𝓝 (mellinBarnesLine S Δ T)))
    (hΓ : ∀ n : ℕ, v ≠ -(n : ℂ))
    (N : ℕ) (τ u : PositiveTime) :
    let w := mellinBarnesLine S Δ T
    (∀ n : ℕ, -w.1 ≠ -(n : ℂ)) → (∀ n : ℕ, 1 + w.1 ≠ -(n : ℂ)) →
    v + w.1 - v' ≠ 0 →
    Tendsto (fun a => bcf_ocy_fixedKernelIntegrand N (e a) (qWhittakerGamma τ (e a))
      (bcfQScaledZeta N τ (e a) u) (R a) (d a) (z a, z' a) (t a)) l
      (𝓝 (Complex.Gamma (-w.1) * Complex.Gamma (1 + w.1) *
        (Complex.Gamma v / Complex.Gamma (w.1 + v)) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * w.1 + (τ.1 : ℂ) * (v * w.1 + w.1 ^ 2 / 2)) /
          (v + w.1 - v') * w.2 / (2 * Real.pi * Complex.I) ^ 2)) := by
  intro w hm hp hsep
  let s := fun a => (mellinBarnesLine (R a) (d a) (t a)).1
  let k := fun a => (mellinBarnesLine (R a) (d a) (t a)).2
  have hs : Tendsto s l (𝓝 w.1) := continuous_fst.continuousAt.tendsto.comp hP
  have hk : Tendsto k l (𝓝 w.2) := continuous_snd.continuousAt.tendsto.comp hP
  -- Combine the Gamma, normalized product, phase, argument, and Jacobian limits.
  have hgm := (Complex.continuousAt_Gamma (-w.1) hm).tendsto.comp hs.neg
  have hgp := (Complex.continuousAt_Gamma (1 + w.1) hp).tendsto.comp (hs.const_add 1)
  have hratio := (bcf_q_gamma_ratio_tendsto he hz hs hΓ).pow (N + 1)
  have harg := bcf_q_centered_argument_tendsto he hs N u
  have hphase := bcf_q_centered_phase_tendsto he hz hs τ
  have hj := bcf_q_centered_jacobian_tendsto he hz hz' hs hsep
  let D := (2 * Real.pi * Complex.I : ℂ) ^ 2
  have h := ((((((hgm.mul hgp).mul hratio).mul (harg.mul hphase)).mul hj).mul hk).div_const D)
  rw [← Complex.exp_add, mul_one_div] at h
  nth_rw 1 [add_comm v w.1] at h
  refine h.congr fun a => ?_
  let ε := ((e a).1 : ℂ)
  let q := qWhittakerQ (e a)
  let Q := fun x : ℂ => Complex.exp (-(ε * x))
  let P := qPochhammerInf q
  let B := (1 : ℂ) - (q.1 : ℂ)
  let J := Complex.exp ((Real.log (((e a).1 / (1 - q.1)) ^ (N + 1) * u.1) : ℂ) * s a)
  let C := Complex.exp (((τ.1 / (e a).1 : ℝ) : ℂ) * s a)
  let E := Complex.exp (((τ.1 / (e a).1 ^ 2 : ℝ) : ℂ) * (Q (z a + s a) - Q (z a)))
  -- Split the centered exponential and recover the original integrand algebraically.
  have hC : Complex.exp ((τ.1 : ℂ) * (ε⁻¹ * s a + (ε ^ 2)⁻¹ *
      Q (z a) * (Complex.exp (-(ε * s a)) - 1))) = C * E := by
    have hn : ε ≠ 0 := Complex.ofReal_ne_zero.mpr (e a).2.ne'
    unfold C E
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow,
      show Q (z a + s a) = Q (z a) * Complex.exp (-(ε * s a)) by simp only [Q, mul_add, neg_add, Complex.exp_add]]
    change (τ.1 : ℂ) * (ε⁻¹ * s a + (ε ^ 2)⁻¹ * Q (z a) * (Complex.exp (-(ε * s a)) - 1)) =
      (τ.1 : ℂ) / ε * s a + (τ.1 : ℂ) / ε ^ 2 * (Q (z a) * Complex.exp (-(ε * s a)) - Q (z a))
    ring
  have hJ : Complex.exp ((Real.log (-(bcfQScaledZeta N τ (e a) u).1) : ℂ) * s a) =
      J * C * (B ^ s a) ^ (N + 1) := by
    have h1 := bcf_q_argument_centering_eq N τ (e a) u (s a)
    simpa only [J, C, B, q, Complex.ofReal_sub, Complex.ofReal_one] using h1
  simp only [Function.comp_def, neg_mul, bcf_ocy_fixedKernelIntegrand]
  change Complex.Gamma (-(s a)) * Complex.Gamma (1 + s a) *
      (((P (Q (z a + s a)) / P (Q (z a))) * B ^ s a) ^ (N + 1)) *
      (J * Complex.exp ((τ.1 : ℂ) * (ε⁻¹ * s a +
        (ε ^ 2)⁻¹ * Q (z a) * (Complex.exp (-(ε * s a)) - 1)))) *
        (Q (z a) * -ε / (Q (z a + s a) - Q (z' a))) * k a / D =
    Complex.Gamma (-(s a)) * Complex.Gamma (1 + s a) *
      Complex.exp ((Real.log (-(bcfQScaledZeta N τ (e a) u).1) : ℂ) * s a) *
      E * (P (Q (z a + s a)) / P (Q (z a))) ^ (N + 1) / (Q (z a + s a) - Q (z' a)) *
        k a * (Q (z a) * -ε) / D
  rw [hC, hJ, mul_pow]
  ring


end KPZErgodicity.GridTail
