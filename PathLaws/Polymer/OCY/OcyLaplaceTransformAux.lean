module

public import PathLaws.Polymer.OCY.OcyLaplaceTransformAux2

public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsDefs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-! Contour estimates and pointwise limits for the finite-rank OCY Laplace transform. -/

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped BigOperators Topology

private theorem half_le_ocy_cos_sq_sub_sin_sq :
    1 / 2 ≤ Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
  rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
    Real.cos_pi_div_four]
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith only [hsqrt, Real.sqrt_nonneg (2 : ℝ)]

/-- The vertical-ray phase bound in BCF `step2bdd` for the contour `CaCsdef`
with vertex one and angle `π/8`. The Gaussian in the inner coordinate is
centered at the negative imaginary part of the outer contour point. -/
theorem bcf_ocy_vertical_phase_bound (r : ℝ) (v s : ℂ)
    (hre : v.re = 1 - Real.cos (Real.pi / 8) * |r|)
    (him : v.im = Real.sin (Real.pi / 8) * r) (hs : s.re = 2 - v.re) :
    (v * s + s ^ 2 / 2).re ≤ -(s.im + v.im) ^ 2 / 2 + 7 / 2 - r ^ 2 / 8 := by
  let c := Real.cos (Real.pi / 8)
  let d := Real.sin (Real.pi / 8)
  -- Completing the square isolates the dependence on the outer coordinate.
  have hphase : (v * s + s ^ 2 / 2).re =
      -(s.im + v.im) ^ 2 / 2 + 3 / 2 + c * |r| - (c ^ 2 - d ^ 2) * r ^ 2 / 2 := by
    change v.re = 1 - c * |r| at hre
    change v.im = d * r at him
    simp only [Complex.add_re, pow_two, Complex.mul_re, Complex.div_ofNat_re, hs, hre, him]
    linear_combination -(c ^ 2 / 2) * (sq_abs r)
  -- The angle is strictly below π/4, so the outer quadratic coefficient is negative.
  have hangle : 1 / 2 ≤ c ^ 2 - d ^ 2 := half_le_ocy_cos_sq_sub_sin_sq
  have hlinear : c * |r| ≤ |r| := mul_le_of_le_one_left (abs_nonneg r) (Real.cos_le_one _)
  have habs : |r| ≤ 2 + r ^ 2 / 8 := by
    nlinarith only [sq_nonneg (|r| - 4), sq_abs r]
  have hquadratic := mul_le_mul_of_nonneg_right hangle (sq_nonneg r)
  rw [hphase]
  linarith only [hlinear, habs, hquadratic]

/-- The change-of-variable factor in BCF `pwlimits2` converges at each pair
of contour points for which the limiting Cauchy denominator is nonzero. -/
theorem bcf_ocy_q_jacobian_tendsto (v v' s : ℂ) (hsep : v + s - v' ≠ 0) :
    Tendsto (fun ε : ℝ => Complex.exp (-((ε : ℂ) * v)) * -(ε : ℂ) /
      (Complex.exp (-((ε : ℂ) * (v + s))) - Complex.exp (-((ε : ℂ) * v'))))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (v + s - v'))) := by
  -- Divide out the common first-order factor using the slopes of the exponentials.
  have hderiv (z : ℂ) : HasDerivAt (fun ε : ℂ => Complex.exp (-(ε * z))) (-z) 0 := by
    simpa only [id_eq, one_mul, mul_neg, zero_mul, neg_zero, Complex.exp_zero, mul_one] using
      ((hasDerivAt_id (0 : ℂ)).mul_const (-z)).cexp
  have hzero : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hpunct : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
    exact Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hε).ne'
  have hslope : Tendsto (fun ε : ℝ => (ε : ℂ)⁻¹ *
      (Complex.exp (-((ε : ℂ) * (v + s))) - Complex.exp (-((ε : ℂ) * v'))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(v + s - v'))) := by
    rw [show -(v + s - v') = -(v + s) - -v' by ring]
    simpa only [Function.comp_def, Pi.sub_apply, zero_add, zero_mul, neg_zero, Complex.exp_zero,
      sub_self, sub_zero, smul_eq_mul] using
      ((hderiv (v + s)).sub (hderiv v')).tendsto_slope_zero.comp hpunct
  have hnum : Tendsto (fun ε : ℝ => -Complex.exp (-((ε : ℂ) * v))) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa only [Function.comp_apply, zero_mul, neg_zero, Complex.exp_zero] using
      (Complex.continuous_exp.continuousAt.tendsto.comp (hzero.mul_const v).neg).neg
  have hquot := hnum.div hslope (neg_ne_zero.mpr hsep)
  rw [neg_div_neg_eq] at hquot
  refine hquot.congr' (Filter.Eventually.of_forall fun ε => ?_)
  change -Complex.exp (-((ε : ℂ) * v)) / (_ * _) = Complex.exp (-((ε : ℂ) * v)) * -(ε : ℂ) / _
  rw [div_mul_eq_div_div, div_inv_eq_mul, neg_mul, mul_neg]

/-- On the vertical rays in BCF `compactifyprop`, the Jacobian factor in
`pwlimits2` has a bound proportional to the modulus of the outer q-coordinate. -/
theorem bcf_ocy_q_vertical_jacobian_bound (ε : PositiveTime) (v v' s : ℂ)
    (hv' : v'.re ≤ 1) (hs : (v + s).re = 2) :
    ‖Complex.exp (-((ε.1 : ℂ) * v)) * -(ε.1 : ℂ) /
      (Complex.exp (-((ε.1 : ℂ) * (v + s))) - Complex.exp (-((ε.1 : ℂ) * v')))‖ ≤
      (Real.exp (-(ε.1 * v.re)) * ε.1) /
        (Real.exp (-ε.1) - Real.exp (-(ε.1 * 2))) := by
  -- The two exponential coordinates have moduli at least q and exactly q².
  have hnorm (z : ℂ) : ‖Complex.exp (-((ε.1 : ℂ) * z))‖ =
      Real.exp (-(ε.1 * z.re)) := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have houter : Real.exp (-ε.1) ≤ ‖Complex.exp (-((ε.1 : ℂ) * v'))‖ := by
    rw [hnorm, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_of_le_one_right ε.2.le hv'
  have hgap : 0 < Real.exp (-ε.1) - Real.exp (-(ε.1 * 2)) := by
    apply sub_pos.mpr
    have hε : 0 < ε.1 := ε.2
    exact Real.exp_lt_exp.mpr (by linarith only [hε])
  -- The reverse triangle inequality keeps this radial separation in the denominator.
  have hsep : Real.exp (-ε.1) - Real.exp (-(ε.1 * 2)) ≤
      ‖Complex.exp (-((ε.1 : ℂ) * (v + s))) - Complex.exp (-((ε.1 : ℂ) * v'))‖ := by
    rw [← hs, ← hnorm]
    exact (sub_le_sub_right houter _).trans ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _))
  rw [norm_div, norm_mul, hnorm, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg ε.2.le]
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le ε.2.le) hgap hsep

/-- The cubic exponential remainder used in BCF `pwlimits4` vanishes after
division by the square of the small parameter, for each fixed argument. -/
private theorem tendsto_exp_remainder_div_sq (z : ℂ) :
    Tendsto (fun ε : ℂ =>
      (Complex.exp (-(ε * z)) - (1 - ε * z + ε ^ 2 * z ^ 2 / 2)) / ε ^ 2)
      (𝓝 0) (𝓝 0) := by
  have hnorm : Tendsto (fun ε : ℂ => ‖-(ε * z)‖) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℂ => ‖-(ε * z)‖) 0 := by fun_prop
    simpa only [zero_mul, neg_zero, norm_zero] using hc.tendsto
  -- The exponential series after its quadratic term is bounded by the cube
  -- of the argument times the exponential of its norm.
  have hbound : Asymptotics.IsBigO (𝓝 (0 : ℂ))
      (fun ε : ℂ => Complex.exp (-(ε * z)) - (1 - ε * z + ε ^ 2 * z ^ 2 / 2))
      (fun ε : ℂ => ε ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (‖z‖ ^ 3 * Real.exp 1) ?_
    filter_upwards [hnorm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε
    have htaylor : (∑ m ∈ Finset.range 3, (-(ε * z)) ^ m / (m.factorial : ℂ)) =
        1 - ε * z + ε ^ 2 * z ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
      ring
    calc
      ‖Complex.exp (-(ε * z)) - (1 - ε * z + ε ^ 2 * z ^ 2 / 2)‖
          ≤ ‖-(ε * z)‖ ^ 3 * Real.exp ‖-(ε * z)‖ := by
            rw [← htaylor]
            exact Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3
      _ ≤ ‖-(ε * z)‖ ^ 3 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hε.le) (by positivity)
      _ = ‖z‖ ^ 3 * Real.exp 1 * ‖ε ^ 3‖ := by
        rw [norm_neg, norm_mul, mul_pow, norm_pow]
        ring
  have hsmall := hbound.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by decide : 2 < 3))
  exact hsmall.tendsto_div_nhds_zero

/-- BCF `pwlimits4` at fixed `v` and `s`: the term linear in `ε` cancels
against the centering term, leaving the classical phase `v*s + s²/2`. -/
theorem bcf_ocy_q_phase_tendsto (τ : ℝ) (v s : ℂ) :
    Tendsto (fun ε : ℝ => Complex.exp ((τ : ℂ) *
      ((ε : ℂ)⁻¹ * s + ((ε : ℂ) ^ 2)⁻¹ * Complex.exp (-((ε : ℂ) * v)) *
        (Complex.exp (-((ε : ℂ) * s)) - 1))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp ((τ : ℂ) * (v * s + s ^ 2 / 2)))) := by
  have hcoe : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsub := ((tendsto_exp_remainder_div_sq (v + s)).comp hcoe).sub
    ((tendsto_exp_remainder_div_sq v).comp hcoe)
  -- Subtract the two Taylor expansions, cancel their linear terms with the
  -- centering, and pass the remaining exponent through the continuous exponential.
  have hlimit := hsub.const_add (((v + s) ^ 2 - v ^ 2) / 2)
  rw [sub_zero, add_zero, show ((v + s) ^ 2 - v ^ 2) / 2 = v * s + s ^ 2 / 2 by ring] at hlimit
  refine (Complex.continuous_exp.continuousAt.tendsto.comp (hlimit.const_mul (τ : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  have hε₀ : (ε : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.mp hε).ne'
  apply congrArg Complex.exp
  change (τ : ℂ) * (_ + (_ - _)) = _
  simp only [Function.comp_apply]
  rw [show -((ε : ℂ) * (v + s)) = -((ε : ℂ) * v) + -((ε : ℂ) * s) by ring,
    Complex.exp_add]
  field_simp [hε₀]
  ring

/-- BCF `pwlimits1`: after canceling the Plancherel centering, the scaled
spectral parameter contributes the classical factor with exponent `s`. -/
theorem bcf_ocy_q_argument_tendsto (N : ℕ) (u : PositiveTime) (s : ℂ) :
    Tendsto (fun ε : ℝ => Complex.exp
      ((Real.log ((ε / (1 - Real.exp (-ε))) ^ (N + 1) * u.1) : ℂ) * s))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp ((Real.log u.1 : ℂ) * s))) := by
  -- The derivative at zero gives the first-order normalization of 1 - q.
  have hd : HasDerivAt (fun ε : ℝ => 1 - Real.exp (-ε)) 1 0 := by
    simpa only [neg_zero, Real.exp_zero, one_mul, id_eq, neg_neg, Function.comp_apply] using
      ((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_id (0 : ℝ)).neg).const_sub 1
  have hslope : Tendsto (fun ε : ℝ => ε⁻¹ * (1 - Real.exp (-ε))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] using
      hd.tendsto_slope_zero_right
  have hratio : Tendsto (fun ε : ℝ => ε / (1 - Real.exp (-ε))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_inv_rev, inv_inv, inv_one, div_eq_mul_inv, mul_comm] using hslope.inv₀ one_ne_zero
  -- The limiting argument of the real logarithm is positive.
  have hu : Tendsto (fun ε : ℝ => (ε / (1 - Real.exp (-ε))) ^ (N + 1) * u.1)
      (𝓝[>] (0 : ℝ)) (𝓝 u.1) := by
    simpa only [one_pow, one_mul] using (hratio.pow (N + 1)).mul_const u.1
  have hlog := (Real.continuousAt_log u.2.ne').tendsto.comp hu
  exact (Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp hlog).mul_const s)

/-- The short-detour phase estimate in the proof of BCF `postasymlemma`.
The product of the outer distance and the inner real part gives the decay. -/
theorem bcf_ocy_detour_phase_bound (r : ℝ) (v s : ℂ)
    (hre : v.re = 1 - Real.cos (Real.pi / 8) * |r|)
    (him : v.im = Real.sin (Real.pi / 8) * r)
    (hx : 1 / 2 ≤ s.re) (hR : s.re ≤ 2 - v.re)
    (hy : |s.im| ≤ Real.tan (Real.pi / 8) / 4) :
    (v * s + s ^ 2 / 2).re ≤ 6 - Real.cos (Real.pi / 8) * |r| * s.re / 8 := by
  let c := Real.cos (Real.pi / 8)
  let d := Real.sin (Real.pi / 8)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd : 0 < d := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdc : d ^ 2 / c ≤ c / 2 := by
    apply (div_le_iff₀ hc).2
    have hunit : d ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hangle : 1 / 2 ≤ c ^ 2 - d ^ 2 := half_le_ocy_cos_sq_sub_sin_sq
    nlinarith only [hunit, hangle]
  -- Bound the imaginary cross term by the detour height times the outer height.
  have himag : -(v.im * s.im) ≤ c * |r| / 8 := by
    calc
      -(v.im * s.im) ≤ |v.im * s.im| := neg_le_abs _
      _ = d * |r| * |s.im| := by rw [him, abs_mul, abs_mul, abs_of_pos hd]
      _ ≤ d * |r| * (d / c / 4) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.tan_eq_sin_div_cos] using hy) (by positivity)
      _ = (d ^ 2 / c) * (|r| / 4) := by ring
      _ ≤ c * |r| / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hdc (show 0 ≤ |r| / 4 by positivity)
        linarith only [hmul]
  -- Use the upper endpoint of the detour to absorb the quadratic term in s.
  have hreal : v.re * s.re + s.re ^ 2 / 2 ≤
      (3 / 2 - c * |r| / 2) * s.re := by
    change v.re = 1 - c * |r| at hre
    have hmul := mul_le_mul_of_nonneg_right hR (show 0 ≤ s.re by linarith only [hx])
    rw [hre] at hmul ⊢
    nlinarith only [hmul]
  have habsorb : c * |r| / 8 ≤ c * |r| * s.re / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ c * |r| by positivity)]
  have hshift : (v * s + s ^ 2 / 2).re ≤ (3 / 2 - c * |r| / 4) * s.re := by
    simp only [Complex.add_re, pow_two, Complex.mul_re, Complex.div_ofNat_re]
    linarith only [hreal, himag, habsorb, sq_nonneg s.im]
  -- The smaller coefficient of the real decay can absorb the linear prefactor.
  have hR' : s.re ≤ 1 + c * |r| := by linarith only [hR, hre]
  have hremaining : (3 / 2 - c * |r| / 8) * s.re ≤ 6 := by
    by_cases hb : 0 ≤ 3 / 2 - c * |r| / 8
    · have hmul := mul_le_mul_of_nonneg_left hR' hb
      nlinarith only [hmul, sq_nonneg (c * |r| - 6), show 0 ≤ c * |r| by positivity]
    · have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb)
        (show 0 ≤ s.re by linarith only [hx])
      linarith only [hmul]
  linarith only [hshift, hremaining]

/-- The shifted Gaussian majorant used after BCF `eqnest` is integrable.
Its integral grows at most exponentially in the size of the shift. -/
theorem bcf_ocy_vertical_majorant (β a : ℝ) (hβ : 0 < β) (ha : 0 ≤ a) (b : ℝ) :
    let f := fun y : ℝ => Real.exp (-β * (y + b) ^ 2 + a * |y|)
    Integrable f ∧
      (∫ y, f y) ≤ (Real.exp (a ^ 2 / (2 * β)) * Real.sqrt (Real.pi / (β / 2))) *
        Real.exp (a * |b|) := by
  intro f
  let g := fun y : ℝ => Real.exp (-(β / 2) * y ^ 2)
  let A := Real.exp (a ^ 2 / (2 * β) + a * |b|)
  -- Translate the Gaussian by b, then absorb the linear growth into half of its quadratic.
  have hg : Integrable g := integrable_exp_neg_mul_sq (half_pos hβ)
  have htrans : Integrable (fun y => A * g (y + b)) :=
    ((measurePreserving_add_right volume b).integrable_comp_of_integrable hg).const_mul A
  have hbound (y : ℝ) : f y ≤ A * g (y + b) := by
    have habs := abs_add_le (y + b) (-b)
    rw [show (y + b) + -b = y by ring, abs_neg] at habs
    have hsq : a * |y + b| ≤ β / 2 * (y + b) ^ 2 + a ^ 2 / (2 * β) := by
      have hsq' := sq_nonneg (β * |y + b| - a)
      rw [show (β * |y + b| - a) ^ 2 =
        β ^ 2 * (y + b) ^ 2 - 2 * β * a * |y + b| + a ^ 2 by
          rw [← sq_abs (y + b)]
          ring] at hsq'
      rw [← mul_le_mul_iff_right₀ (show 0 < 2 * β by positivity)]
      field_simp [hβ.ne']
      nlinarith only [hsq']
    dsimp only [f, A, g]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [hsq, mul_le_mul_of_nonneg_left habs ha])
  have hf : Integrable f := htrans.mono' (by dsimp only [f]; fun_prop)
    (ae_of_all _ fun y => by
      simpa only [f, Real.norm_eq_abs, Real.abs_exp] using hbound y)
  refine ⟨hf, (integral_mono hf htrans hbound).trans_eq ?_⟩
  -- Translation preserves Lebesgue measure and the remaining Gaussian integral is explicit.
  rw [integral_const_mul, integral_add_right_eq_self g b]
  change A * (∫ y : ℝ, Real.exp (-(β / 2) * y ^ 2)) = _
  rw [integral_gaussian, show A = _ by exact Real.exp_add _ _]
  ring

/-- Joint measurability of the pulled-back integrand in BCF `kvvprime`.
The four segment breaks are Borel, and the Gamma poles form a countable set. -/
theorem measurable_bcf_ocy_integrand (N : ℕ) (τ u : PositiveTime) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => bcfOcyIntegrand N τ u p.1.1 p.1.2 p.2) := by
  have hGamma : Measurable Complex.Gamma := by
    apply ContinuousOn.measurable_of_countable_compl
      (s := (Set.range fun n : ℕ => -(n : ℂ))ᶜ)
    · intro z hz
      exact (Complex.continuousAt_Gamma z fun n e => hz ⟨n, e.symm⟩).continuousWithinAt
    · simpa only [compl_compl] using Set.countable_range (fun n : ℕ => -(n : ℂ))
  have hv : Measurable bcfOcyContour := by
    unfold bcfOcyContour
    dsimp only
    apply Measurable.prodMk
    · fun_prop
    · exact (Measurable.piecewise measurableSet_Iio measurable_const measurable_const).add
        measurable_const
  let R := fun p : (ℝ × ℝ) × ℝ => 2 - (bcfOcyContour p.1.1).1.re
  have hR : Measurable R := measurable_const.sub
    (Complex.continuous_re.measurable.comp (hv.fst.comp measurable_fst.fst))
  have ht : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
  have hs : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      mellinBarnesLine (R p) (Real.tan (Real.pi / 8) / 4) p.2) := by
    unfold mellinBarnesLine
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    refine Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) ?_
    exact Measurable.piecewise (measurableSet_Iio.preimage ht) (by fun_prop) (by fun_prop)
  unfold bcfOcyIntegrand
  change Measurable (fun p : (ℝ × ℝ) × ℝ =>
    let v := bcfOcyContour p.1.1
    let v' := bcfOcyContour p.1.2
    let s := mellinBarnesLine (R p) (Real.tan (Real.pi / 8) / 4) p.2
    _)
  have hv₁ := hv.comp (measurable_fst.fst : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1))
  have hv₂ := hv.comp (measurable_fst.snd : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2))
  dsimp only
  fun_prop

/-- The parameterized integral giving the kernel in BCF `kvvprime` is jointly
measurable once its entry integrals exist. -/
theorem measurable_bcf_ocy_kernel (N : ℕ) (τ u : PositiveTime)
    (hK : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r')) :
    Measurable (fun p : ℝ × ℝ => bcfOcyKernel N τ u hK p.1 p.2) :=
  (measurable_bcf_ocy_integrand N τ u).stronglyMeasurable.integral_prod_right'.measurable

/-- The phase estimate in BCF `finiteSprop`, uniformly for bounded outer
coordinates. On the vertical line the principal period is centered at `-v.im`
in the inner coordinate. Taylor remainders bound the centered phase. -/
theorem bcf_ocy_q_vertical_phase_period_bound (τ : PositiveTime) (B : ℝ) (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ v s : ℂ, ‖v‖ ≤ B → (v + s).re = 2 → |ε * (v + s).im| ≤ Real.pi →
        ‖Complex.exp ((τ.1 : ℂ) *
          ((ε : ℂ)⁻¹ * s + ((ε : ℂ) ^ 2)⁻¹ * Complex.exp (-((ε : ℂ) * v)) *
            (Complex.exp (-((ε : ℂ) * s)) - 1)))‖ ≤
          C * Real.exp (-(τ.1 * Real.exp (-2) * (2 / Real.pi ^ 2)) * (v + s).im ^ 2) := by
  let C := Real.exp (τ.1 * (2 * (B ^ 2 * Real.exp B)))
  refine ⟨C, Real.exp_pos _, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with ε hε hsmall
  intro v s hv hre him
  have hεpos : 0 < ε := hε
  let s₀ := (2 : ℂ) - v
  let phase := fun s : ℂ => (τ.1 : ℂ) *
    ((ε : ℂ)⁻¹ * s + ((ε : ℂ) ^ 2)⁻¹ * Complex.exp (-((ε : ℂ) * v)) *
      (Complex.exp (-((ε : ℂ) * s)) - 1))
  -- The linear terms cancel at the center, and the quadratic remainders are
  -- bounded uniformly in the outer compact set.
  let rem := fun z : ℂ => Complex.exp (-((ε : ℂ) * z)) - (1 - (ε : ℂ) * z)
  have hrem (z : ℂ) (hz : ‖z‖ ≤ B) : ‖rem z‖ ≤ ε ^ 2 * (B ^ 2 * Real.exp B) := by
    have hseries : (∑ m ∈ Finset.range 2, (-((ε : ℂ) * z)) ^ m / (m.factorial : ℂ)) =
        1 - (ε : ℂ) * z := by norm_num [Finset.sum_range_succ, Nat.factorial, sub_eq_add_neg]
    have hx : ‖-((ε : ℂ) * z)‖ ≤ ε * B := by
      rw [norm_neg, norm_mul, Complex.norm_of_nonneg hεpos.le]
      exact mul_le_mul_of_nonneg_left hz hεpos.le
    have hy : ε * B ≤ B := mul_le_of_le_one_left (by linarith only [hB]) hsmall.le
    calc
      _ ≤ ‖-((ε : ℂ) * z)‖ ^ 2 * Real.exp ‖-((ε : ℂ) * z)‖ := by
        dsimp only [rem]
        rw [← hseries]
        exact Complex.norm_exp_sub_sum_le_norm_mul_exp _ 2
      _ ≤ (ε * B) ^ 2 * Real.exp B :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (Real.exp_le_exp.mpr (hx.trans hy))
          (Real.exp_pos _).le (sq_nonneg _)
      _ = _ := by ring
  have hcen : ‖Complex.exp (phase s₀)‖ ≤ C := by
    have hs : phase s₀ = (τ.1 : ℂ) * ((ε : ℂ) ^ 2)⁻¹ * (rem 2 - rem v) := by
      dsimp only [phase, rem, s₀]
      rw [mul_assoc ((ε : ℂ) ^ 2)⁻¹, mul_sub (Complex.exp (-((ε : ℂ) * v))),
        mul_one, ← Complex.exp_add,
        show -((ε : ℂ) * v) + -((ε : ℂ) * (2 - v)) = -((ε : ℂ) * 2) by ring]
      have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεpos.ne'
      field_simp [hε']
      ring
    have hrem₂ := hrem 2 (by norm_num; exact hB)
    have hdiff := (norm_sub_le (rem 2) (rem v)).trans
      (add_le_add hrem₂ (hrem v hv))
    rw [Complex.norm_exp, hs]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg τ.2.le,
      Complex.norm_of_nonneg hεpos.le]
    calc
      _ ≤ τ.1 * (ε ^ 2)⁻¹ * (ε ^ 2 * (B ^ 2 * Real.exp B) + ε ^ 2 * (B ^ 2 * Real.exp B)) :=
        mul_le_mul_of_nonneg_left hdiff (mul_nonneg τ.2.le (inv_nonneg.mpr (sq_nonneg _)))
      _ = _ := by field_simp [hεpos.ne']; ring
  -- Subtract the value at zero imaginary part before estimating the cosine.
  have hexp (z : ℂ) : (Complex.exp (-((ε : ℂ) * z))).re =
      Real.exp (-(ε * z.re)) * Real.cos (ε * z.im) := by
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hphase (z : ℂ) :
      (phase z).re = τ.1 * (ε⁻¹ * z.re + (ε ^ 2)⁻¹ *
        (Real.exp (-(ε * (v + z).re)) * Real.cos (ε * (v + z).im) -
         Real.exp (-(ε * v.re)) * Real.cos (ε * v.im))) := by
    dsimp only [phase]
    rw [mul_assoc ((ε : ℂ) ^ 2)⁻¹, mul_sub, mul_one,
      ← Complex.exp_add, show -((ε : ℂ) * v) + -((ε : ℂ) * z) = -((ε : ℂ) * (v + z)) by ring]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, sub_zero, hexp]
  have hs₀ : v + s₀ = 2 := by dsimp [s₀]; ring
  have hsr : s.re = s₀.re := by
    have h := congrArg Complex.re hs₀
    simp only [Complex.add_re] at hre h
    norm_num at h
    linarith only [hre, h]
  have hdiff : (phase s).re = (phase s₀).re +
      τ.1 * (ε ^ 2)⁻¹ * Real.exp (-(ε * 2)) * (Real.cos (ε * (v + s).im) - 1) := by
    rw [hphase, hphase, hsr, hre, hs₀]
    norm_num
    ring
  have hcos := Real.cos_le_one_sub_mul_cos_sq him
  have hp : τ.1 * (ε ^ 2)⁻¹ * Real.exp (-(ε * 2)) *
        (Real.cos (ε * (v + s).im) - 1) ≤
      -(τ.1 * Real.exp (-2) * (2 / Real.pi ^ 2)) * (v + s).im ^ 2 := by
    calc
      _ ≤ τ.1 * (ε ^ 2)⁻¹ * Real.exp (-(ε * 2)) *
          (-(2 / Real.pi ^ 2) * (ε * (v + s).im) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hcos])
          (mul_nonneg (mul_nonneg τ.2.le (inv_nonneg.mpr (sq_nonneg _))) (Real.exp_pos _).le)
      _ = -(τ.1 * Real.exp (-(ε * 2)) * (2 / Real.pi ^ 2)) * (v + s).im ^ 2 := by
        field_simp [hεpos.ne']
      _ ≤ _ := by
        have h := Real.exp_le_exp.mpr (show (-2 : ℝ) ≤ -(ε * 2) by linarith only [hsmall])
        have hcoef := mul_le_mul_of_nonneg_left h τ.2.le
        have hscale := mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ (2 / Real.pi ^ 2) * (v + s).im ^ 2 by positivity)
        nlinarith only [hscale]
  change ‖Complex.exp (phase s)‖ ≤ _
  rw [Complex.norm_exp, hdiff, Real.exp_add]
  apply mul_le_mul (by simpa only [Complex.norm_exp] using hcen) (Real.exp_le_exp.mpr hp)
    (Real.exp_pos _).le (Real.exp_pos _).le

/-- The BCF `gwwprimeeqn` Pochhammer factor is holomorphic in its argument.
The locally uniform product uses the geometric majorant of `continuous_qPochhammerInf`. -/
theorem differentiable_qPochhammerInf (q : QParameter) : Differentiable ℂ (qPochhammerInf q) := by
  intro z
  let D := Metric.ball (0 : ℂ) (‖z‖ + 1)
  have hz : z ∈ D := by
    change dist z 0 < ‖z‖ + 1
    rw [dist_zero_right]
    exact lt_add_one _
  let f := fun (n : ℕ) (a : ℂ) => -(a * (q.1 : ℂ) ^ n)
  have hsum := ((summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left (‖z‖ + 1))
  have hprod := hsum.hasProdLocallyUniformlyOn_nat_one_add (f := f) Metric.isOpen_ball
    (Eventually.of_forall fun n a (ha : a ∈ D) => by
      have hb : ‖a‖ < ‖z‖ + 1 := by simpa only [D, Metric.mem_ball, dist_zero_right] using ha
      simp only [f, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg q.2.1.le]
      exact mul_le_mul_of_nonneg_right hb.le (pow_nonneg q.2.1.le n))
    (fun _ => by dsimp only [f]; fun_prop)
  have hd : DifferentiableOn ℂ (fun x => ∏' i : ℕ, (1 + f i x)) D :=
    hprod.differentiableOn (Eventually.of_forall fun n => by
      simp only [← Finset.prod_fn]
      exact DifferentiableOn.finsetProd fun _ _ => by dsimp only [f]; fun_prop) Metric.isOpen_ball
  change DifferentiableAt ℂ (fun x : ℂ => ∏' i : ℕ, (1 - x * (q.1 : ℂ) ^ i)) z
  simpa only [f, ← sub_eq_add_neg] using
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- The denominator Pochhammer factor in BCF `gwwprimeeqn` can vanish only
at a reciprocal integer power of the base. -/
theorem qPochhammerInf_ne_zero (q : QParameter) (z : ℂ)
    (hz : ∀ n : ℕ, z ≠ ((q.1 : ℂ) ^ n)⁻¹) : qPochhammerInf q z ≠ 0 := by
  simp only [qPochhammerInf, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n hn
    have hq : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.2.1.ne'
    apply hz n
    rw [← one_div, eq_div_iff (pow_ne_zero n hq)]
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hn)).symm
  · simpa only [norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg q.2.1.le] using
      (summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left ‖z‖

end KPZErgodicity.GridTail
