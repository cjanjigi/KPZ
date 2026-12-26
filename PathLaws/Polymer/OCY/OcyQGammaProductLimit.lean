module

public import PathLaws.Polymer.OCY.OcyQGammaLogSeries
import PathLaws.Macdonald.QPochhammer
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Joint q-Gamma limits for BCF `pwlimits3`, following the product and recurrence
arguments identified in Astra §5. -/

open Filter Set
open scoped Topology BigOperators

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_exp_compensated_log_partial_prod (p q : ℕ → ℂ)
    (hp : ∀ n, p n ≠ 0) (hq : ∀ n, q n ≠ 0) (u : ℂ) (k : ℕ) :
    Complex.exp (∑ n ∈ Finset.range k, (Complex.log (p n) - Complex.log (q n) -
        u * (Complex.log (q (n + 1)) - Complex.log (q n)))) =
      ((∏ n ∈ Finset.range k, p n) / ∏ n ∈ Finset.range k, q n) *
        Complex.exp (-(u * (Complex.log (q k) - Complex.log (q 0)))) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Telescope the compensating differences before exponentiating.
  have he := Finset.sum_range_sub (fun n => Complex.log (q n)) k
  rw [Finset.sum_sub_distrib] at he
  rw [he, show (∑ x ∈ Finset.range k, Complex.log (p x)) -
      (∑ x ∈ Finset.range k, Complex.log (q x)) - u * (Complex.log (q k) - Complex.log (q 0)) =
        ((∑ x ∈ Finset.range k, Complex.log (p x)) -
        (∑ x ∈ Finset.range k, Complex.log (q x))) + -(u * (Complex.log (q k) - Complex.log (q 0))) by ring,
    Complex.exp_add, Complex.exp_sub, Complex.exp_sum, Complex.exp_sum]
  simp_rw [Complex.exp_log (hp _), Complex.exp_log (hq _)]

private theorem bcf_q_pochhammer_at_q_ne_zero (q : QParameter) :
    qPochhammerInf q (q.1 : ℂ) ≠ 0 := by
  apply PathLaws.Macdonald.qPochhammerInf_ne_zero q
  simpa only [Complex.norm_of_nonneg q.2.1.le] using q.2.2

private theorem bcf_one_sub_q_ne_zero (q : QParameter) : (1 : ℂ) - (q.1 : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr q.2.2.ne')

/-- On the right half-plane, exponentiating Astra's compensated q-log series
gives the reciprocal q-Gamma product for the limit in BCF `pwlimits3`.
Telescoping supplies the normalizing power. The convergence input is
`bcf_q_gamma_log_series_tendsto`. -/
private theorem bcf_q_gamma_log_exp_eq (ε : PositiveTime) (z : ℂ) (hz : 0 < z.re)
    (hS : Summable (bcfQGammaLogSummand ε.1 z)) :
    let q := qWhittakerQ ε
    Complex.exp (∑' n, bcfQGammaLogSummand ε.1 z n) =
      (qPochhammerInf q (Complex.exp (-(ε.1 : ℂ) * z)) / qPochhammerInf q (q.1 : ℂ)) *
        ((1 : ℂ) - (q.1 : ℂ)) ^ (z - 1) := by
  intro q
  let w := Complex.exp (-(ε.1 : ℂ) * z)
  let p := fun n : ℕ => 1 - w * (q.1 : ℂ) ^ n
  let d := fun n : ℕ => 1 - (q.1 : ℂ) * (q.1 : ℂ) ^ n
  have hexp (n : ℕ) : (q.1 : ℂ) ^ n = Complex.exp (-(ε.1 : ℂ) * (n : ℂ)) := by
    rw [show (q.1 : ℂ) = Complex.exp (-(ε.1 : ℂ)) by
          simp only [q, qWhittakerQ, Complex.ofReal_exp, Complex.ofReal_neg], ← Complex.exp_nat_mul]
    rw [mul_comm]
  have hp (n : ℕ) : p n = 1 - Complex.exp (-(ε.1 : ℂ) * (z + n)) := by
    rw [show p n = 1 - w * (q.1 : ℂ) ^ n from rfl, hexp, ← Complex.exp_add, mul_add]
  have hd (n : ℕ) : d n = 1 - Complex.exp (-(ε.1 : ℂ) * ((n : ℂ) + 1)) := by
    rw [show d n = 1 - (q.1 : ℂ) * (q.1 : ℂ) ^ n from rfl, ← pow_succ', hexp, Nat.cast_succ]
  have hn {x : ℂ} (hx : 0 < x.re) : 1 - Complex.exp (-(ε.1 : ℂ) * x) ≠ 0 := by
    have hE : ‖Complex.exp (-(ε.1 : ℂ) * x)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, neg_mul]
      exact neg_neg_of_pos (mul_pos ε.2 hx)
    exact sub_ne_zero.mpr fun he => hE.not_ge (by rw [← he, norm_one])
  have hp₀ (n : ℕ) : p n ≠ 0 := by
    rw [hp]
    apply hn
    rw [Complex.add_re, Complex.natCast_re]
    exact add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg _)
  have hd₀ (n : ℕ) : d n ≠ 0 := by rw [hd]; apply hn; simp; positivity
  have hEq (n : ℕ) : bcfQGammaLogSummand ε.1 z n =
      Complex.log (p n) - Complex.log (d n) - (z - 1) * (Complex.log (d (n + 1)) - Complex.log (d n)) := by
    simp only [bcfQGammaLogSummand, hp, hd, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℂ) + 1 + (z - 1) = z + n by ring]
  -- The logarithm at the upper endpoint tends to log 1.
  have hDN : Tendsto d atTop (𝓝 1) := by
    have hpw := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(q.1 : ℂ)‖ < 1 by simpa only [Complex.norm_of_nonneg q.2.1.le] using q.2.2)
    simpa only [d, mul_zero, sub_zero] using tendsto_const_nhds.sub (hpw.const_mul (q.1 : ℂ))
  have hDLog : Tendsto (fun n => Complex.log (d n)) atTop (𝓝 0) := by
    simpa only [Complex.log_one, Function.comp_def] using (continuousAt_clog (Complex.one_mem_slitPlane)).tendsto.comp hDN
  -- The lower endpoint supplies the power of 1 - q.
  have hNorm : Tendsto (fun n => Complex.exp (-((z - 1) * (Complex.log (d n) - Complex.log (d 0)))))
      atTop (𝓝 (((1 : ℂ) - (q.1 : ℂ)) ^ (z - 1))) := by
    have hlim := Complex.continuous_exp.continuousAt.tendsto.comp
      ((hDLog.sub_const (Complex.log (d 0))).const_mul (z - 1)).neg
    have h0 : d 0 = (1 : ℂ) - (q.1 : ℂ) := by simp [d]
    rw [show (-((z - 1) * (0 - Complex.log (d 0)))) = Complex.log (d 0) * (z - 1) by ring,
      ← Complex.cpow_def_of_ne_zero (hd₀ 0), h0] at hlim
    simpa only [Function.comp_def, h0] using hlim
  -- Pass the finite Pochhammer quotients and the compensating power to the limit.
  have htarget := ((PathLaws.Macdonald.tendsto_qPochhammer q w).div
    (PathLaws.Macdonald.tendsto_qPochhammer q (q.1 : ℂ))
    (bcf_q_pochhammer_at_q_ne_zero q)).mul hNorm
  apply tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp hS.hasSum.tendsto_sum_nat)
  refine htarget.congr fun n => ?_
  change (qPochhammer q w n / qPochhammer q (q.1 : ℂ) n) *
      Complex.exp (-((z - 1) * (Complex.log (d n) - Complex.log (d 0)))) =
    Complex.exp (∑ j ∈ Finset.range n, bcfQGammaLogSummand ε.1 z j)
  simp_rw [hEq, bcf_exp_compensated_log_partial_prod p d hp₀ hd₀]
  rfl

/-- On the right half-plane, exponentiating Astra's compensated classical log series
gives the reciprocal Gamma function for the limit in BCF `pwlimits3`.
Telescoping reduces the finite products to Euler's Gamma limit. The convergence
input is `bcf_q_gamma_log_series_tendsto`. -/
private theorem bcf_gamma_log_exp_eq (z : ℂ) (hz : 0 < z.re)
    (hS : Summable (bcfGammaLogSummand z)) :
    Complex.exp (∑' n, bcfGammaLogSummand z n) = (Complex.Gamma z)⁻¹ := by
  let p := fun n : ℕ => z + (n : ℂ)
  let d := fun n : ℕ => (n : ℂ) + 1
  have hp (n : ℕ) : p n ≠ 0 := by
    have hh : 0 < (p n).re := by
      simp only [p, Complex.add_re, Complex.natCast_re]
      exact add_pos_of_pos_of_nonneg hz (Nat.cast_nonneg _)
    exact fun h => by rw [h, Complex.zero_re] at hh; exact (lt_irrefl _ hh)
  have hd (n : ℕ) : d n ≠ 0 := by
    rw [show d n = ((n + 1 : ℕ) : ℂ) from (Nat.cast_succ n).symm]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hEq (n : ℕ) : bcfGammaLogSummand z n =
      Complex.log (p n) - Complex.log (d n) - (z - 1) * (Complex.log (d (n + 1)) - Complex.log (d n)) := by
    simp only [bcfGammaLogSummand, p, d, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℂ) + 1 + (z - 1) = z + n by ring]
  -- The two index-shift corrections to the reciprocal Euler product tend to one.
  have hfrac : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hfrac' : Tendsto (fun n : ℕ => ((n : ℂ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (tendsto_add_atTop_iff_nat 1).mpr hfrac
  have h₁ : Tendsto (fun n : ℕ => ((n : ℂ) + 1) / ((n : ℂ) + 2)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds.sub hfrac' (f := fun _ => (1 : ℂ))
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have h₂ : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    field_simp
    ring
  have h₂ : Tendsto (fun n : ℕ => ((n : ℂ) + 2) / (z + ((n : ℂ) + 1))) atTop (𝓝 1) := by
    have hfrom := ((tendsto_const_nhds.sub hfrac.neg (f := fun _ => (1 : ℂ))).div
      (tendsto_const_nhds.add (hfrac.const_mul z) (f := fun _ => (1 : ℂ))) (by simp))
    simp only [neg_zero, sub_zero, mul_zero, add_zero, div_self one_ne_zero] at hfrom
    refine hfrom.congr fun n => ?_
    change (1 - -((n : ℂ) + 1)⁻¹) / (1 + z * ((n : ℂ) + 1)⁻¹) = _
    have hn : (n : ℂ) + 1 ≠ 0 := hd n
    rw [show 1 + z * ((n : ℂ) + 1)⁻¹ = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) by
      field_simp; ring]
    rw [div_div_eq_mul_div]
    congr 1
    field_simp
    ring
  -- Euler’s Gamma sequence gives the limit of the remaining factor.
  have hΓ : Tendsto (fun n : ℕ => (Complex.GammaSeq z (n + 1))⁻¹) atTop
      (𝓝 (Complex.Gamma z)⁻¹) := by
    apply ((tendsto_add_atTop_iff_nat 1).mpr (Complex.GammaSeq_tendsto_Gamma z)).inv₀
    exact Complex.Gamma_ne_zero fun n h => by
      have h' := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at h'
      linarith only [hz, Nat.cast_nonneg (α := ℝ) n, h']
  have hpart := (hΓ.mul (((continuousAt_cpow_const (b := z) Complex.one_mem_slitPlane).tendsto.comp
    h₁).mul h₂))
  simp only [Complex.one_cpow, mul_one] at hpart
  apply tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat))
  refine hpart.congr fun n => ?_
  -- Identify the finite compensated product at the positive index k = n + 1.
  let k := n + 1
  have hk : 0 < (k : ℝ) := by dsimp only [k]; positivity
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hkp : (k : ℂ) + 1 ≠ 0 := hd k
  have hfac : (∏ j ∈ Finset.range k, d j) = (k.factorial : ℂ) := by
    have he (j : ℕ) : d j = ((j + 1 : ℕ) : ℂ) := (Nat.cast_succ j).symm
    simp only [he, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hfac₀ : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (k : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hk')
  have hppow : ((k : ℂ) + 1) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hkp)
  have hcast : (n : ℂ) + 2 = (k : ℂ) + 1 := by dsimp only [k]; push_cast; ring
  simp only [Function.comp_def, hcast, ← Nat.cast_succ]
  rw [Nat.cast_succ k]
  change (Complex.GammaSeq z k)⁻¹ * ((((k : ℂ) / ((k : ℂ) + 1)) ^ z) * (((k : ℂ) + 1) / p k)) =
    Complex.exp (∑ j ∈ Finset.range k, bcfGammaLogSummand z j)
  simp_rw [hEq, bcf_exp_compensated_log_partial_prod p d hp hd]
  rw [hfac, show Complex.exp (-((z - 1) * (Complex.log (d k) - Complex.log (d 0)))) =
      d k ^ ((1 : ℂ) - z) by
    simp only [d, Nat.cast_zero, zero_add, Complex.log_one, sub_zero, Complex.cpow_def_of_ne_zero hkp]
    congr 1
    ring]
  have hepow : ((k : ℂ) / ((k : ℂ) + 1)) ^ z =
      (k : ℂ) ^ z / ((k : ℂ) + 1) ^ z := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one] using
      Complex.div_cpow_ofReal_nonneg hk.le (by positivity : 0 ≤ (k : ℝ) + 1) z
  rw [hepow, Complex.GammaSeq, inv_div, Finset.prod_range_succ, ← show p k = z + (k : ℂ) from rfl]
  simp only [d]
  rw [Complex.cpow_sub _ _ hkp, Complex.cpow_one]
  field_simp [hfac₀, hpow, hppow, hp k]
  rfl

/-- The reciprocal q-Gamma Pochhammer expression in BCF `pwlimits3`
converges jointly in the deformation parameter and its argument
on the right half-plane. -/
private theorem bcf_q_reciprocal_gamma_tendsto_right {α : Type*} {l : Filter α} [l.NeBot]
    {e : α → PositiveTime} {z : α → ℂ} {v : ℂ}
    (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) (hv : 0 < v.re) :
    Tendsto (fun t => bcfReciprocalQGamma (e t) (z t)) l (𝓝 (Complex.Gamma v)⁻¹) := by
  -- Exponentiate the accepted joint convergence of compensated log series.
  obtain ⟨hSum, hS, hlim⟩ := bcf_q_gamma_log_series_tendsto he hz hv
  have hExp := Complex.continuous_exp.continuousAt.tendsto.comp hlim
  rw [bcf_gamma_log_exp_eq v hv hS.of_norm] at hExp
  refine hExp.congr' ?_
  filter_upwards [hSum, (Complex.continuous_re.continuousAt.tendsto.comp hz).eventually
    (eventually_gt_nhds hv)] with t ht hpos
  exact bcf_q_gamma_log_exp_eq (e t) (z t) hpos ht.of_norm

/-- The first-order exponential expansion gives the joint limit of the recurrence
factor used to extend BCF `pwlimits3` beyond the right half-plane. -/
private theorem bcf_q_recurrence_factor_tendsto {α : Type*} {l : Filter α}
    {e : α → PositiveTime} {z : α → ℂ} {v : ℂ}
    (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun t => (1 - Complex.exp (-((e t).1 : ℂ) * z t)) /
      (1 - ((qWhittakerQ (e t)).1 : ℂ))) l (𝓝 v) := by
  let c := fun t => -((e t).1 : ℂ)
  have hc : Tendsto c l (𝓝 0) := by
    simpa only [c, Function.comp_apply, Complex.ofReal_zero, neg_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (he.mono_right nhdsWithin_le_nhds)).neg
  -- The divided difference extends continuously with value exp′(0) = 1.
  let D := dslope Complex.exp 0
  have hderiv := Complex.hasDerivAt_exp 0
  have hD₀ : D 0 = 1 := by
    rw [show D 0 = deriv Complex.exp 0 from dslope_same _ _, hderiv.deriv, Complex.exp_zero]
  have hD : Tendsto D (𝓝 0) (𝓝 1) :=
    hD₀ ▸ (continuousAt_dslope_same.mpr hderiv.differentiableAt : ContinuousAt D 0).tendsto
  have hcz : Tendsto (fun t => c t * z t) l (𝓝 0) := by
    simpa only [zero_mul] using hc.mul hz
  have hquot := ((hD.comp hcz).mul hz).div (hD.comp hc) one_ne_zero
  rw [one_mul, div_one] at hquot
  -- Cancel the common scale in the two first-order factors, including at z = 0.
  have hfactor (w : ℂ) : w * D w = Complex.exp w - 1 := by
    simpa only [D, sub_zero, smul_eq_mul, Complex.exp_zero] using
      sub_smul_dslope Complex.exp 0 w
  refine hquot.congr fun t => ?_
  change D (c t * z t) * z t / D (c t) = _
  have hne : c t ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (e t).2.ne')
  calc
    _ = (c t * (D (c t * z t) * z t)) / (c t * D (c t)) :=
      (mul_div_mul_left _ _ hne).symm
    _ = ((c t * z t) * D (c t * z t)) / (c t * D (c t)) := by ring
    _ = _ := by
      rw [hfactor, hfactor, ← neg_div_neg_eq]
      simp only [c, neg_sub, qWhittakerQ, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The recurrence for the reciprocal product in BCF `pwlimits3` follows
by removing the first Pochhammer factor. -/
private theorem bcf_q_reciprocal_gamma_recurrence (ε : PositiveTime) (z : ℂ) :
    let q := qWhittakerQ ε
    bcfReciprocalQGamma ε z =
      ((1 - Complex.exp (-(ε.1 : ℂ) * z)) / ((1 : ℂ) - (q.1 : ℂ))) *
        bcfReciprocalQGamma ε (z + 1) := by
  intro q
  let w := Complex.exp (-(ε.1 : ℂ) * z)
  let d := (1 : ℂ) - (q.1 : ℂ)
  have hd : d ≠ 0 := bcf_one_sub_q_ne_zero q
  have hmul : Complex.exp (-(ε.1 : ℂ) * (z + 1)) = w * (q.1 : ℂ) := by
    simp only [w, mul_add, mul_one, Complex.exp_add]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rfl
  -- Split off the first factor with the accepted Pochhammer product identity.
  have hP : qPochhammerInf q w = (1 - w) * qPochhammerInf q (w * (q.1 : ℂ)) := by
    simpa only [qPochhammer, Finset.prod_range_one, pow_zero, mul_one, pow_one] using
      (PathLaws.Macdonald.qPochhammer_mul_tail_arg q w 1).symm
  change (qPochhammerInf q w / qPochhammerInf q (q.1 : ℂ)) * d ^ (z - 1) =
    (1 - w) / d * ((qPochhammerInf q (Complex.exp (-(ε.1 : ℂ) * (z + 1))) /
      qPochhammerInf q (q.1 : ℂ)) * d ^ (z + 1 - 1))
  rw [hmul, hP, add_sub_cancel_right, Complex.cpow_sub _ _ hd, Complex.cpow_one]
  ring

section

/-- BCF `pwlimits3`. The reciprocal product converges jointly, with recurrence extending beyond the right half-plane. -/
theorem bcf_q_reciprocal_gamma_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {e : α → PositiveTime} {z : α → ℂ} {v : ℂ}
    (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun t => bcfReciprocalQGamma (e t) (z t)) l (𝓝 (Complex.Gamma v)⁻¹) := by
  -- Descend one unit using the q-recurrence and the classical reciprocal recurrence.
  have hstep {z' : α → ℂ} {v' : ℂ} (hZ : Tendsto z' l (𝓝 v'))
      (hnext : Tendsto (fun t => bcfReciprocalQGamma (e t) (z' t + 1)) l
        (𝓝 (Complex.Gamma (v' + 1))⁻¹)) :
      Tendsto (fun t => bcfReciprocalQGamma (e t) (z' t)) l (𝓝 (Complex.Gamma v')⁻¹) := by
    -- The rescaled recurrence factor converges to the moving argument's limit.
    have hrec := bcf_q_recurrence_factor_tendsto he hZ
    have H := hrec.mul hnext
    -- Mathlib's reciprocal recurrence also holds at Gamma poles.
    have hG : (Complex.Gamma v')⁻¹ = v' * (Complex.Gamma (v' + 1))⁻¹ := by
      simpa only [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one v'
    rw [← hG] at H
    exact H.congr fun t => (bcf_q_reciprocal_gamma_recurrence (e t) (z' t)).symm
  -- Choose a finite shift into the right half-plane and descend by induction.
  obtain ⟨m, hm⟩ := exists_nat_gt (-v.re)
  have hShift (n : ℕ) (z' : α → ℂ) (v' : ℂ) (hZ : Tendsto z' l (𝓝 v'))
      (hn : 0 < v'.re + n) :
      Tendsto (fun t => bcfReciprocalQGamma (e t) (z' t)) l (𝓝 (Complex.Gamma v')⁻¹) := by
    induction n generalizing z' v' with
    | zero =>
      exact bcf_q_reciprocal_gamma_tendsto_right he hZ (by simpa only [Nat.cast_zero, add_zero] using hn)
    | succ n ih =>
      refine hstep hZ (ih (fun t => z' t + 1) (v' + 1) (hZ.add_const 1) ?_)
      simp only [Complex.add_re, Complex.one_re, Nat.cast_succ] at hn ⊢
      linarith only [hn]
  exact hShift m z v hz (by linarith only [hm])

/-- BCF `pwlimits3`. The normalized quotient converges jointly away from numerator Gamma poles. -/
theorem bcf_q_gamma_ratio_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {e : α → PositiveTime} {z s : α → ℂ} {v a : ℂ}
    (he : Tendsto (fun t => (e t).1) l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v))
    (hs : Tendsto s l (𝓝 a)) (hv : ∀ n : ℕ, v ≠ -(n : ℂ)) :
    Tendsto (fun t =>
      let q := qWhittakerQ (e t)
      let Q := fun w : ℂ => Complex.exp (-((e t).1 : ℂ) * w)
      (qPochhammerInf q (Q (z t + s t)) / qPochhammerInf q (Q (z t))) *
        ((1 : ℂ) - (q.1 : ℂ)) ^ s t) l (𝓝 (Complex.Gamma v / Complex.Gamma (v + a))) := by
  -- The pole exclusion gives a nonzero limit for the divisor reciprocal.
  have hn : Complex.Gamma v ≠ 0 := Complex.Gamma_ne_zero hv
  have h₁ := bcf_q_reciprocal_gamma_tendsto he hz
  have h₂ := bcf_q_reciprocal_gamma_tendsto he (hz.add hs)
  have h := h₂.div h₁ (inv_ne_zero hn)
  have hLim : (Complex.Gamma (v + a))⁻¹ / (Complex.Gamma v)⁻¹ =
      Complex.Gamma v / Complex.Gamma (v + a) := by
    rw [div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
  rw [hLim] at h
  -- Cancel the common Pochhammer normalization and subtract the exponents.
  refine h.congr ?_
  intro t
  let q := qWhittakerQ (e t)
  let Q := fun w : ℂ => Complex.exp (-((e t).1 : ℂ) * w)
  let d := (1 : ℂ) - (q.1 : ℂ)
  let P := qPochhammerInf q
  have hd : d ≠ 0 := bcf_one_sub_q_ne_zero q
  have hpq : P (q.1 : ℂ) ≠ 0 := bcf_q_pochhammer_at_q_ne_zero q
  have hzPow : d ^ (z t - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hd)
  change ((P (Q (z t + s t)) / P (q.1 : ℂ)) * d ^ (z t + s t - 1)) /
      ((P (Q (z t)) / P (q.1 : ℂ)) * d ^ (z t - 1)) =
    (P (Q (z t + s t)) / P (Q (z t))) * d ^ s t
  rw [show z t + s t - 1 = (z t - 1) + s t by ring, Complex.cpow_add _ _ hd]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  calc
    _ = (P (Q (z t + s t)) * (P (Q (z t)))⁻¹ * d ^ s t) *
        (P (q.1 : ℂ) * (P (q.1 : ℂ))⁻¹) * (d ^ (z t - 1) * (d ^ (z t - 1))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hpq, mul_inv_cancel₀ hzPow, mul_one, mul_one]

end

end KPZErgodicity.GridTail
