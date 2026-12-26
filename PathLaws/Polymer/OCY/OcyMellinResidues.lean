module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_mellin_reflection (s : ℂ) :
    Complex.Gamma (-s) * Complex.Gamma (1 + s) = -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
  rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, div_neg, neg_div]

private theorem bcf_amplitude_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) :
    DifferentiableAt ℂ (fun w => (Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) s := by
  simp only [div_eq_mul_inv]
  have hInv := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const v)
  have hpart := ((differentiable_const (c := Complex.Gamma v)).mul hInv).pow (N + 1)
  have hden' : DifferentiableAt ℂ (fun w => (v + w - v')⁻¹) s := by fun_prop (disch := exact hden)
  exact ((hpart s).mul (by fun_prop)).mul hden'

private theorem bcf_unparametrized_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) (hsin : Complex.sin (Real.pi * s) ≠ 0) :
    DifferentiableAt ℂ (bcfUnparametrizedIntegrand N τ u v v') s := by
  have hrel (w : ℂ) : bcfUnparametrizedIntegrand N τ u v v' w =
      (-(Real.pi : ℂ) / Complex.sin (Real.pi * w)) *
       ((Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) := by
    rw [bcfUnparametrizedIntegrand, bcf_mellin_reflection]; ring
  rw [show bcfUnparametrizedIntegrand N τ u v v' = _ from funext hrel]
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => -(Real.pi : ℂ) / Complex.sin (Real.pi * w)) s := by
    fun_prop (disch := exact hsin)
  exact h₁.mul (bcf_amplitude_differentiableAt N τ u hden)

/-- BCF `eq5.11` and `PFChoiceOfPathZKPZ`. Select the inner line by
testing for a pole between the saddle and the height offset `3/8`. The
integer `ℓ` counts the positive poles to the left of the selected line. -/
theorem bcf_steep_line_selection (θ x : ℝ) (hx : x ≤ θ - 1 / 4) :
    let ℓ := bcfSteepPoleCount θ x
    let p := bcfSteepLineIndex θ x
    (p = 1 ∨ p = 2) ∧
      x + ℓ + 1 / 8 ≤ θ + (p : ℝ) / 4 ∧
      θ + (p : ℝ) / 4 + 1 / 8 ≤ x + (ℓ + 1 : ℕ) ∧
      ∀ k : ℤ, 1 / 8 ≤ |θ + (p : ℝ) / 4 - (x + k)| := by
  dsimp only [bcfSteepPoleCount, bcfSteepLineIndex]
  let ℓ := ⌊θ + 3 / 8 - x⌋₊
  -- The floor places consecutive poles around the three-eighths threshold.
  have hlo : x + ℓ ≤ θ + 3 / 8 := by
    have h := Nat.floor_le (show 0 ≤ θ + 3 / 8 - x by linarith only [hx])
    linarith only [h]
  have hhi : θ + 3 / 8 < x + (ℓ + 1 : ℕ) := by
    have h := Nat.lt_floor_add_one (θ + 3 / 8 - x)
    push_cast
    linarith only [h]
  push_cast at hhi
  let p : ℕ := if θ ≤ x + ℓ then 2 else 1
  -- Choose the quarter-line on the opposite side of the nearby pole.
  have hchoice : (p = 1 ∨ p = 2) ∧ (p = 2 ↔ θ ≤ x + ℓ) ∧
      x + ℓ + 1 / 8 ≤ θ + (p : ℝ) / 4 ∧
      θ + (p : ℝ) / 4 + 1 / 8 ≤ x + (ℓ + 1 : ℕ) := by
    by_cases h : θ ≤ x + ℓ
    · norm_num [p, h, Nat.cast_add]
      constructor <;> linarith only [h, hlo]
    · norm_num [p, h, Nat.cast_add]
      constructor <;> linarith only [not_le.mp h, hhi]
  rcases hchoice with ⟨hp, _, hleft, hright⟩
  change (p = 1 ∨ p = 2) ∧ _
  refine ⟨hp, hleft, hright, fun k => ?_⟩
  -- Every other integer pole lies beyond one of the two neighboring poles.
  rcases le_or_gt k (ℓ : ℤ) with hk | hk
  · have hk' : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
    exact (le_abs_self _).trans' (by linarith only [hleft, hk'])
  · have hk' : ((ℓ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
    exact (neg_le_abs _).trans' (by linarith only [hright, hk'])


/-- BCF `PFeq62` and `PFeq2.40`. At the integer pole `k`, the sine period
gives the factor `(-1)^(k+1)` before changing the circle orientation. -/
theorem bcf_mellin_pole_limit (k : ℕ) :
    Tendsto (fun s : ℂ => (s - k) * (Complex.Gamma (-s) * Complex.Gamma (1 + s)))
      (𝓝[≠] (k : ℂ)) (𝓝 ((-1 : ℂ) ^ (k + 1))) := by
  let πc : ℂ := Real.pi
  have hπ : πc ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin (πc * (k : ℂ)) = 0 := by
    simpa only [πc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      mul_comm Real.pi, Complex.ofReal_zero] using congrArg Complex.ofReal (Real.sin_nat_mul_pi k)
  have hcos : Complex.cos (πc * (k : ℂ)) = (-1 : ℂ) ^ k := by
    simpa only [πc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one, mul_comm Real.pi] using
      congrArg Complex.ofReal (Real.cos_nat_mul_pi k)
  have hlinear := (hasDerivAt_id (k : ℂ)).const_mul πc
  change HasDerivAt (fun s : ℂ => πc * s) (πc * 1) (k : ℂ) at hlinear
  rw [mul_one] at hlinear
  have hderiv := (Complex.hasDerivAt_sin (πc * (k : ℂ))).comp (k : ℂ) hlinear
  rw [hcos, mul_comm] at hderiv
  have hlim : Tendsto (fun s : ℂ => Complex.sin (πc * s) / (s - k)) (𝓝[≠] (k : ℂ))
      (𝓝 (πc * (-1 : ℂ) ^ k)) := by
    exact hderiv.tendsto_slope.congr' (Eventually.of_forall fun s => by
      simp only [slope_def_field, Function.comp_apply, hsin, sub_zero])
  have hconst : Tendsto (fun _ : ℂ => -πc) (𝓝[≠] (k : ℂ)) (𝓝 (-πc)) := tendsto_const_nhds
  have hlim' := hconst.div hlim (mul_ne_zero hπ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hvalue : -πc / (πc * (-1 : ℂ) ^ k) = (-1 : ℂ) ^ (k + 1) := by
    rw [neg_div, div_mul_eq_div_div, div_self hπ, one_div, ← inv_pow, inv_neg, inv_one, pow_succ,
      mul_neg, mul_one]
  rw [hvalue] at hlim'
  refine hlim'.congr' (Eventually.of_forall fun s => ?_)
  change -(Real.pi : ℂ) / (Complex.sin (Real.pi * s) / (s - k)) =
    (s - k) * (Complex.Gamma (-s) * Complex.Gamma (1 + s))
  rw [bcf_mellin_reflection, div_div_eq_mul_div]
  ring

/-- BCF `eq5.11` and `PFeq2.40`. An isolated inner pole contributes the
signed residue after the clockwise orientation and the `2πi` normalization. -/
theorem bcf_clockwise_mellin_residue (N : ℕ) (τ u : PositiveTime) (v v' : ℂ) (k : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρ₂ : ρ < ‖v + (k : ℂ) - v'‖) :
    let f := bcfUnparametrizedIntegrand N τ u v v'
    CircleIntegrable f (k : ℂ) ρ ∧
    -((2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ w in C((k : ℂ), ρ), f w)) =
      (-1 : ℂ) ^ k *
        ((Complex.Gamma v / Complex.Gamma ((k : ℂ) + v)) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * k + (τ.1 : ℂ) * (v * k + (k : ℂ) ^ 2 / 2)) /
          (v + (k : ℂ) - v')) := by
  intro f
  let A (w : ℂ) := (Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')
  let g (w : ℂ) := (w - (k : ℂ)) * f w
  -- The disk contains no other sine pole or Cauchy pole.
  have hdiff (w : ℂ) (hw : w ∈ Metric.closedBall (k : ℂ) ρ \ {(k : ℂ)}) :
      DifferentiableAt ℂ f w := by
    have hw' := mem_closedBall_iff_norm.mp hw.1
    have hsep : v + w - v' ≠ 0 := by
      intro hh
      have heq : w - (k : ℂ) = -(v + (k : ℂ) - v') := by linear_combination hh
      rw [heq, norm_neg] at hw'
      exact (not_lt_of_ge hw') hρ₂
    have hsin : Complex.sin (Real.pi * w) ≠ 0 := by
      intro hh
      obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.mp hh
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hwj : w = (j : ℂ) := mul_left_cancel₀ hp (hj.trans (mul_comm _ _))
      rw [hwj, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at hw'
      have hunit : |j - (k : ℤ)| < 1 := by exact_mod_cast hw'.trans_lt hρ₁
      have hjk : j = (k : ℤ) := by obtain ⟨_, _⟩ := abs_lt.mp hunit; omega
      exact hw.2 (mem_singleton_iff.mpr (by simpa only [hjk, Int.cast_natCast] using hwj))
    exact bcf_unparametrized_differentiableAt N τ u hsep hsin
  have hcont : ContinuousOn f (Metric.closedBall (k : ℂ) ρ \ {(k : ℂ)}) :=
    fun w hw => (hdiff w hw).continuousAt.continuousWithinAt
  have hsph : Metric.sphere (k : ℂ) ρ ⊆ Metric.closedBall (k : ℂ) ρ \ {(k : ℂ)} := by
    intro w hw
    exact ⟨Metric.sphere_subset_closedBall hw, fun hm => by
      rw [mem_singleton_iff.mp hm, Metric.mem_sphere, dist_self] at hw
      exact hρ.ne' hw.symm⟩
  refine ⟨(hcont.mono hsph).circleIntegrable hρ.le, ?_⟩
  -- Multiply by the local analytic amplitude and take the pole limit.
  have hlimit : Tendsto g (𝓝[≠] (k : ℂ)) (𝓝 (((-1 : ℂ) ^ (k + 1)) * A k)) := by
    have hden : v + (k : ℂ) - v' ≠ 0 := norm_pos_iff.mp (hρ.trans hρ₂)
    have hA : ContinuousAt A (k : ℂ) := (bcf_amplitude_differentiableAt N τ u hden).continuousAt
    refine ((bcf_mellin_pole_limit k).mul (hA.tendsto.mono_left nhdsWithin_le_nhds)).congr'
      (Eventually.of_forall fun w => ?_)
    simp only [f, bcfUnparametrizedIntegrand, g, A]
    ring
  -- Cauchy’s integral formula gives the counterclockwise residue.
  have heq : (∮ w in C((k : ℂ), ρ), f w) =
      (2 * Real.pi * Complex.I : ℂ) • (((-1 : ℂ) ^ (k + 1)) * A k) := calc
    _ = ∮ w in C((k : ℂ), ρ), (w - (k : ℂ))⁻¹ • g w := by
      refine circleIntegral.integral_congr hρ.le fun w hw => ?_
      have hn : w - (k : ℂ) ≠ 0 := sub_ne_zero.mpr fun hh => (hsph hw).2 (mem_singleton_iff.mpr hh)
      simp only [smul_eq_mul, g, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
      hρ countable_empty ((continuousOn_id.sub continuousOn_const).mul hcont)
      (fun w hw => ((differentiableAt_id.sub_const _).mul
        (hdiff w ⟨Metric.ball_subset_closedBall hw.1.1, hw.1.2⟩))) hlimit
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [heq, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, pow_succ]
  dsimp only [A]
  ring


end KPZErgodicity.GridTail
