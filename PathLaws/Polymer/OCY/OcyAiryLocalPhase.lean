module

public import PathLaws.Polymer.OCY.OcyChainDefs

@[expose] public section

/-! # The BCF saddle phase on the local Airy scale -/

namespace KPZErgodicity.GridTail

open Filter Set PathLaws.Polymer.OCY
open scoped Topology

noncomputable section

private theorem digamma_at_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((Complex.digamma (x : ℂ)).re : ℂ) := by
  -- The accepted digamma series has real summands at a positive real saddle.
  have hterm (n : ℕ) : ((n : ℂ) + 1)⁻¹ - ((x : ℂ) + n)⁻¹ =
      (((((n : ℝ) + 1)⁻¹ - (x + n)⁻¹) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [(bcf_digamma_series (z := x) (by simpa only [Complex.ofReal_re])).2]
  simp_rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_neg, ← Complex.ofReal_add,
    Complex.ofReal_re]

private theorem trigamma_at_real (x : ℝ) (hx : 0 < x) :
    deriv Complex.digamma (x : ℂ) = ((deriv Complex.digamma (x : ℂ)).re : ℂ) := by
  -- The inverse-square series gives the same reality property for trigamma.
  have hterm (n : ℕ) : (((x : ℂ) + n) ^ 2)⁻¹ = ((((x + n) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [(bcf_digamma_derivatives (z := x) (by simpa only [Complex.ofReal_re])).1.deriv]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

private theorem centered_weight_exp (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (h : ℂ) (hh : ‖h‖ ≤ θ.1 / 2)
    (hcritical : τ.1 = ((N : ℝ) + 1) * (deriv Complex.digamma θ.1).re) :
    ∃ R : ℂ,
      ‖R‖ ≤ (2 / 3) * ‖h‖ ^ 4 / θ.1 ^ 3 ∧
      bcfSteepWeight N τ u θ ((θ.1 : ℂ) + h) =
        Complex.exp (-(((N : ℝ) + 1 : ℝ) : ℂ) *
          ((∑' n : ℕ, ((θ.1 + n) ^ 3)⁻¹ : ℝ) : ℂ) * (h ^ 3 / 3) -
          ((Real.log u.1 + ((N : ℝ) + 1) *
            (θ.1 * (deriv Complex.digamma θ.1).re - (Complex.digamma θ.1).re) : ℝ) : ℂ) * h +
          (((N : ℝ) + 1 : ℝ) : ℂ) * R) := by
  obtain ⟨R, hR, hGamma⟩ := bcf_gamma_saddle_remainder θ.1 θ.2 h hh
  refine ⟨R, hR, ?_⟩
  -- Restore the linear and quadratic terms before raising the ratio to the rank.
  let x := θ.1
  let L := Complex.digamma (x : ℂ) * h + deriv Complex.digamma (x : ℂ) * (h ^ 2 / 2)
  let A : ℝ := ∑' n : ℕ, ((x + n) ^ 3)⁻¹
  have hterm (n : ℕ) : (((x : ℂ) + n) ^ 3)⁻¹ = ((((x + n) ^ 3)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsum : (∑' n : ℕ, (((x : ℂ) + n) ^ 3)⁻¹) = (A : ℂ) := by
    rw [show (A : ℂ) = _ from Complex.ofReal_tsum (fun n : ℕ => ((x + n) ^ 3)⁻¹)]
    exact tsum_congr hterm
  change Complex.Gamma ((x : ℂ) + h) / Complex.Gamma x * Complex.exp (-L) =
    Complex.exp (-(∑' n : ℕ, (((x : ℂ) + n) ^ 3)⁻¹) * (h ^ 3 / 3) + R) at hGamma
  rw [hsum] at hGamma
  have hratio : Complex.Gamma ((x : ℂ) + h) / Complex.Gamma x =
      Complex.exp (-(A : ℂ) * (h ^ 3 / 3) + R + L) := by
    calc
      _ = (Complex.Gamma ((x : ℂ) + h) / Complex.Gamma x * Complex.exp (-L)) *
            Complex.exp L := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [hGamma, ← Complex.exp_add]
  -- The exact critical equation cancels the quadratic term in the exponent.
  unfold bcfSteepWeight
  rw [hratio, ← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congrArg Complex.exp
  have hx : 0 < x := zero_lt_one.trans_le θ.2
  have hψ := digamma_at_real x hx
  have hκ := trigamma_at_real x hx
  have hτ : (τ.1 : ℂ) = ((N : ℂ) + 1) * ((deriv Complex.digamma (x : ℂ)).re : ℂ) := by
    exact_mod_cast hcritical
  -- Record only the left-to-right replacements to keep the real-part coefficients.
  have hL : L = ((Complex.digamma (x : ℂ)).re : ℂ) * h +
      ((deriv Complex.digamma (x : ℂ)).re : ℂ) * (h ^ 2 / 2) :=
    congrArg₂ (fun a b : ℂ => a * h + b * (h ^ 2 / 2)) hψ hκ
  rw [hL, hτ]
  change _ = -(((N : ℝ) + 1 : ℝ) : ℂ) * (A : ℂ) * (h ^ 3 / 3) -
    ((Real.log u.1 + ((N : ℝ) + 1) *
      (x * (deriv Complex.digamma x).re - (Complex.digamma x).re) : ℝ) : ℂ) * h +
    (((N : ℝ) + 1 : ℝ) : ℂ) * R
  push_cast
  ring

private theorem cubic_sum_scaled_bounds (x : ℝ) (hx : 0 < x) :
    let A : ℝ := ∑' n : ℕ, ((x + n) ^ 3)⁻¹
    1 / 2 ≤ x ^ 2 * A ∧ x ^ 2 * A ≤ 1 / 2 + x⁻¹ := by
  -- BCF PFeqLargeThetaCircle uses the integral comparison at power three.
  obtain ⟨_, hlo, hhi⟩ := bcf_phase_inverse_power_sum_bounds x 3 hx (by norm_num)
  have hpow (y : ℝ) (hy : 0 ≤ y) : y ^ (-(3 : ℝ)) = (y ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hy, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hterm (n : ℕ) : (x + n) ^ (-(3 : ℝ)) = ((x + n) ^ (3 : ℕ))⁻¹ :=
    hpow _ (by positivity)
  have hmain : x ^ (1 - (3 : ℝ)) / (3 - 1) = 1 / (2 * x ^ (2 : ℕ)) := by
    rw [show 1 - (3 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hx.le,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  simp_rw [hmain, hterm] at hlo hhi
  rw [hpow x hx.le] at hhi
  have hbase : x ^ 2 * (1 / (2 * x ^ 2)) = 1 / 2 := by
    field_simp
  have htail : x ^ 2 * ((x ^ 3)⁻¹) = x⁻¹ := by
    field_simp
  constructor
  · simpa only [hbase] using mul_le_mul_of_nonneg_left hlo (sq_nonneg x)
  · simpa only [mul_add, hbase, htail] using mul_le_mul_of_nonneg_left hhi (sq_nonneg x)

section

/-- BCF `PFeq2.14`. The cubic saddle remainder and finite normalization
give the Airy exponential on the physical scale. -/
theorem bcf_steep_weight_local_tendsto (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop)
    (hscale : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1))
    (hcritical : ∀ᶠ N : ℕ in atTop,
      (bcfTime d N).1 = ((N : ℝ) + 1) * (deriv Complex.digamma (θ N).1).re)
    (harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2) (w : ℂ) :
  let σScale : PositiveTime := ⟨(bcfAiryScale d).1⁻¹, inv_pos.mpr (bcfAiryScale d).2⟩
  Tendsto (fun N => bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N)
    ((θ N).1 + (σScale.1 : ℂ) * w)) atTop
    (𝓝 (Complex.exp (-(w ^ 3) / 3 - (Real.log S.1 : ℂ) * σScale.1 * w))) := by
  let x (N : ℕ) : ℝ := (θ N).1
  let m (N : ℕ) : ℝ := (N : ℝ) + 1
  let A (N : ℕ) : ℝ := ∑' n : ℕ, ((x N + n) ^ 3)⁻¹
  let q : ℝ := (bcfAiryScale d).1⁻¹
  let h : ℂ := (q : ℂ) * w
  let ε (N : ℕ) : ℝ := Real.log (bcfArgument d S N).1 + m N *
    (x N * (deriv Complex.digamma (x N)).re - (Complex.digamma (x N)).re) - Real.log S.1
  have hx (N : ℕ) : 0 < x N := zero_lt_one.trans_le (θ N).2
  have hinv : Tendsto (fun N => (x N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hθ
  -- The integral bounds squeeze the scaled cubic sum to one half.
  have hA : Tendsto (fun N => x N ^ 2 * A N) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun N => 1 / 2 + (x N)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) by
        simpa only [add_zero] using hinv.const_add (1 / 2))
    · exact fun N => (cubic_sum_scaled_bounds (x N) (hx N)).1
    · exact fun N => (cubic_sum_scaled_bounds (x N) (hx N)).2
  have hCubic : Tendsto (fun N => m N * A N) atTop (𝓝 (d.1 / 2)) := by
    have hprod := hscale.mul hA
    rw [show d.1 * (1 / 2) = d.1 / 2 by ring] at hprod
    refine hprod.congr fun N => ?_
    change m N / x N ^ 2 * (x N ^ 2 * A N) = m N * A N
    field_simp [(hx N).ne']
  -- The fixed displacement eventually lies in the radius of the saddle estimate.
  have hsmall : ∀ᶠ N in atTop, ‖h‖ ≤ x N / 2 :=
    ((tendsto_atTop.1 hθ) (2 * ‖h‖)).mono (fun _ hN => by linarith only [hN])
  have hexpansion : ∀ᶠ N in atTop, ∃ R : ℂ,
      ‖R‖ ≤ (2 / 3) * ‖h‖ ^ 4 / x N ^ 3 ∧
      bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N) ((x N : ℂ) + h) =
        Complex.exp (-(m N : ℂ) * (A N : ℂ) * (h ^ 3 / 3) -
          ((Real.log S.1 + ε N : ℝ) : ℂ) * h + (m N : ℂ) * R) := by
    filter_upwards [hcritical, hsmall] with N hc hh
    have he : Real.log S.1 + ε N = Real.log (bcfArgument d S N).1 + m N *
        (x N * (deriv Complex.digamma (x N)).re - (Complex.digamma (x N)).re) := by
      dsimp only [ε]
      ring
    rw [he]
    exact centered_weight_exp N (bcfTime d N) (bcfArgument d S N) (θ N) h hh hc
  obtain ⟨R, hR⟩ := hexpansion.choice
  -- The fourth-order remainder vanishes after multiplication by the rank.
  have hRlim : Tendsto (fun N => (m N : ℂ) * R N) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun N => ((2 / 3) * ‖h‖ ^ 4) *
        (m N / x N ^ 2 * (x N)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hscale.mul hinv).const_mul ((2 / 3) * ‖h‖ ^ 4)
    refine squeeze_zero_norm' ?_ hmajor
    filter_upwards [hR] with N hRN
    have hm : 0 ≤ m N := by dsimp only [m]; positivity
    rw [norm_mul, Complex.norm_of_nonneg hm]
    calc
      _ ≤ m N * ((2 / 3) * ‖h‖ ^ 4 / x N ^ 3) :=
        mul_le_mul_of_nonneg_left hRN.1 hm
      _ = _ := by field_simp [(hx N).ne']
  -- The finite normalization contributes only the prescribed limiting linear term.
  obtain ⟨C, _, hε⟩ := harg
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have hmajor : Tendsto (fun N => C / x N ^ 2) atTop (𝓝 0) := by
      simpa only [inv_pow, ← div_eq_mul_inv, zero_pow (by decide : 2 ≠ 0), mul_zero]
        using (hinv.pow 2).const_mul C
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hε) hmajor
  -- The inverse Airy scale cubed cancels d/2 in the limiting cubic coefficient.
  have hq : q ^ 3 = (d.1 / 2)⁻¹ := by
    have hd : 0 ≤ d.1 / 2 := div_nonneg d.2.le (by norm_num)
    dsimp only [q, bcfAiryScale]
    rw [inv_pow, ← Real.rpow_mul_natCast hd]
    norm_num
  have hqC : ((d.1 / 2 : ℝ) : ℂ) * (q : ℂ) ^ 3 = 1 := by
    exact_mod_cast (show (d.1 / 2) * q ^ 3 = 1 by
      rw [hq, mul_inv_cancel₀ (div_pos d.2 (by norm_num)).ne'])
  have hCubicC := (Complex.continuous_ofReal.tendsto (d.1 / 2)).comp hCubic
  have hLinearC := (Complex.continuous_ofReal.tendsto (Real.log S.1)).comp
    (show Tendsto (fun N => Real.log S.1 + ε N) atTop (𝓝 (Real.log S.1)) by
      simpa only [add_zero] using hεlim.const_add (Real.log S.1))
  -- Pass to the limit in the centered exponent and use continuity of exp.
  have hphase := ((hCubicC.neg.mul_const (h ^ 3 / 3)).sub
    (hLinearC.mul_const h)).add hRlim
  have hphaseLimit : -((d.1 / 2 : ℝ) : ℂ) * (h ^ 3 / 3) - (Real.log S.1 : ℂ) * h + 0 =
      -(w ^ 3) / 3 - (Real.log S.1 : ℂ) * q * w := by
    calc
      _ = -(((d.1 / 2 : ℝ) : ℂ) * (q : ℂ) ^ 3) * (w ^ 3 / 3) -
          (Real.log S.1 : ℂ) * q * w := by dsimp only [h]; ring
      _ = _ := by rw [hqC]; ring
  rw [hphaseLimit] at hphase
  refine ((Complex.continuous_exp.tendsto _).comp hphase).congr' ?_
  filter_upwards [hR] with N hRN
  simpa only [Function.comp_apply, Complex.ofReal_mul, ← neg_mul] using hRN.2.symm

end

end
end KPZErgodicity.GridTail
end
