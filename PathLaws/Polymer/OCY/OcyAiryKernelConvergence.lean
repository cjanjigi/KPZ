module

public import PathLaws.LastPassage.WeightedAiryFactorization
public import PathLaws.Polymer.OCY.OcyAiryLocalPhase
public import PathLaws.Polymer.OCY.OcySteepFredholmIdentity
public import PathLaws.Polymer.OCY.OcySteepVerticalBounds

@[expose] public section

namespace KPZErgodicity.GridTail

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology

noncomputable section

private def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

private theorem steep_center (θ : Ici (1 : ℝ)) (r : ℝ)
    (hr : |r| < Real.sqrt (θ.1 / 2 - 1 / 16)) :
    bcfSteepChart θ r = verticalPoint (θ.1 - 1 / 4) r ∧
      deriv (bcfSteepChart θ) r = Complex.I := by
  have hchart : bcfSteepChart θ =ᶠ[𝓝 r] verticalPoint (θ.1 - 1 / 4) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with x hx
    exact ite_eq_left hx.le
  have hderiv : HasDerivAt (verticalPoint (θ.1 - 1 / 4)) Complex.I r := by
    change HasDerivAt (fun x : ℝ => (θ.1 - 1 / 4 : ℝ) + (x : ℂ) * Complex.I) Complex.I r
    simpa only [Complex.ofReal_one, one_mul, id_eq] using!
      (((hasDerivAt_id r).ofReal_comp.mul_const Complex.I).const_add ((θ.1 - 1 / 4 : ℝ) : ℂ))
  exact ⟨hchart.eq_of_nhds, (hderiv.congr_of_eventuallyEq hchart).deriv⟩

private theorem eventually_steep_center (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop) (r : ℝ) :
    ∀ᶠ N in atTop, |r| < Real.sqrt ((θ N).1 / 2 - 1 / 16) := by
  filter_upwards [(tendsto_atTop.1 hθ) (2 * (r ^ 2 + 1))] with N hN
  have harg : 0 ≤ (θ N).1 / 2 - 1 / 16 := by linarith only [hN, sq_nonneg r]
  apply (sq_lt_sq₀ (abs_nonneg r) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt harg]
  linarith only [hN]

private theorem steep_center_poles (x : ℝ) :
    bcfSteepPoleCount x (x - 1 / 4) = 0 ∧ bcfSteepLineIndex x (x - 1 / 4) = 1 := by
  have hcount : bcfSteepPoleCount x (x - 1 / 4) = 0 := by
    rw [bcfSteepPoleCount, show x + 3 / 8 - (x - 1 / 4) = (5 / 8 : ℝ) by ring]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  refine ⟨hcount, ?_⟩
  rw [bcfSteepLineIndex, hcount, Nat.cast_zero, add_zero, ite_eq_right (by linarith)]

private theorem steep_weight_ratio (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (v z : ℂ) :
    bcfSteepWeight N τ u θ v * (bcfSteepWeight N τ u θ z)⁻¹ =
      (Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * (z - v) +
          (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2)) := by
  have hθ : Complex.Gamma θ.1 ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (show 0 < θ.1 from zero_lt_one.trans_le θ.2)
  unfold bcfSteepWeight
  rw [← div_eq_mul_inv, mul_div_mul_comm, ← div_pow, div_div_div_cancel_right₀ hθ,
    ← Complex.exp_sub]
  congr 2
  ring

private def steepAiryPrefactor (α : PositiveTime) (r r' y : ℝ) : ℂ :=
  (-airyMellinFactor α 0 r y) /
    (verticalPoint (α.1 / 4) y - verticalPoint (-α.1 / 4) r') / (2 * Real.pi) ^ 2

private theorem steep_center_integrand (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (α : PositiveTime) (r r' y : ℝ)
    (hr : |α.1⁻¹ * r| < Real.sqrt (θ.1 / 2 - 1 / 16))
    (hr' : |α.1⁻¹ * r'| < Real.sqrt (θ.1 / 2 - 1 / 16)) :
    let σScale : PositiveTime := ⟨α.1⁻¹, show 0 < α.1⁻¹ from inv_pos.mpr α.2⟩
    bcfSteepVerticalIntegrand N τ u θ σScale r r' y =
      steepAiryPrefactor α r r' y *
        (bcfSteepWeight N τ u θ ((θ.1 : ℂ) + (σScale.1 : ℂ) * verticalPoint (-α.1 / 4) r) *
          (bcfSteepWeight N τ u θ ((θ.1 : ℂ) + (σScale.1 : ℂ) * verticalPoint (α.1 / 4) y))⁻¹) := by
  intro σScale
  -- The chart and residue count select the quarter-line and fix both tangents.
  let q : ℂ := (α.1 : ℂ)⁻¹
  let w := verticalPoint (-α.1 / 4) r
  let w' := verticalPoint (-α.1 / 4) r'
  let z := verticalPoint (α.1 / 4) y
  have hα : (α.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.2.ne'
  have hw (t : ℝ) : verticalPoint (θ.1 - 1 / 4) (α.1⁻¹ * t) = θ.1 + q * verticalPoint (-α.1 / 4) t := by
    simp only [verticalPoint, q, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp
    ring
  have hz : verticalPoint (θ.1 + (1 : ℝ) / 4) (α.1⁻¹ * y) = θ.1 + q * z := by
    simp only [verticalPoint, z, q, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp
    ring
  obtain ⟨hv, ht⟩ := steep_center θ _ hr
  have hv' := (steep_center θ _ hr').1
  have hp : bcfSteepLineIndex θ.1 (bcfSteepChart θ (α.1⁻¹ * r)).re = 1 := by
    rw [hv]
    simpa only [verticalPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using (steep_center_poles θ.1).2
  have hs : z - w = verticalPoint (α.1 / 2) (y - r) := by
    simp only [z, w, verticalPoint, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring
  -- Reflection gives the sine factor and centering gives the quotient of weights.
  unfold bcfSteepVerticalIntegrand
  dsimp only [σScale]
  rw [hp, Nat.cast_one, ht, hv, hv', hw, hw]
  simp only [Complex.ofReal_inv]
  change bcfUnparametrizedIntegrand N τ u ((θ.1 : ℂ) + q * w) ((θ.1 : ℂ) + q * w')
      (verticalPoint (θ.1 + 1 / 4) (α.1⁻¹ * y) - ((θ.1 : ℂ) + q * w)) *
      (q * Complex.I) * (q * Complex.I) / (2 * Real.pi * Complex.I) ^ 2 =
    steepAiryPrefactor α r r' y *
      (bcfSteepWeight N τ u θ ((θ.1 : ℂ) + q * w) *
        (bcfSteepWeight N τ u θ ((θ.1 : ℂ) + q * z))⁻¹)
  rw [hz, bcfUnparametrizedIntegrand]
  let V := (θ.1 : ℂ) + q * w
  let V' := (θ.1 : ℂ) + q * w'
  let Z := (θ.1 : ℂ) + q * z
  have hsub : Z - V = q * (z - w) := by dsimp only [Z, V]; ring
  have hcauchy : V + (Z - V) - V' = q * (z - w') := by dsimp only [Z, V, V']; ring
  change Complex.Gamma (-(Z - V)) * Complex.Gamma (1 + (Z - V)) *
      (Complex.Gamma V / Complex.Gamma (Z - V + V)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * (Z - V) + (τ.1 : ℂ) * (V * (Z - V) + (Z - V) ^ 2 / 2)) /
      (V + (Z - V) - V') * (q * Complex.I) * (q * Complex.I) / (2 * Real.pi * Complex.I) ^ 2 =
    steepAiryPrefactor α r r' y *
      (bcfSteepWeight N τ u θ V * (bcfSteepWeight N τ u θ Z)⁻¹)
  rw [← sub_neg_eq_add (1 : ℂ) (Z - V), Complex.Gamma_mul_Gamma_one_sub,
    mul_neg, Complex.sin_neg, div_neg, ← neg_div]
  rw [steep_weight_ratio, sub_add_cancel, hcauchy, hsub, hs]
  have hm : steepAiryPrefactor α r r' y =
      -(q * Real.pi / Complex.sin (Real.pi * (q * verticalPoint (α.1 / 2) (y - r)))) /
        (z - w') / (2 * Real.pi) ^ 2 := by
    unfold steepAiryPrefactor airyMellinFactor
    simp only [verticalPoint, q, z, w', mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  rw [hm]
  let s := q * verticalPoint (α.1 / 2) (y - r)
  let A := (Complex.Gamma V / Complex.Gamma Z) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (V * s + s ^ 2 / 2))
  change -(Real.pi : ℂ) / Complex.sin (Real.pi * s) *
      (Complex.Gamma V / Complex.Gamma Z) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (V * s + s ^ 2 / 2)) /
      (q * (z - w')) * (q * Complex.I) * (q * Complex.I) / (2 * Real.pi * Complex.I) ^ 2 =
    -(q * Real.pi / Complex.sin (Real.pi * s)) / (z - w') / (2 * Real.pi) ^ 2 * A
  rw [mul_assoc (-(Real.pi : ℂ) / Complex.sin (Real.pi * s))]
  change -(Real.pi : ℂ) / Complex.sin (Real.pi * s) * A / (q * (z - w')) *
    (q * Complex.I) * (q * Complex.I) / (2 * Real.pi * Complex.I) ^ 2 = _
  have hκ : (2 * Real.pi * Complex.I : ℂ) ^ 2 = -(2 * Real.pi : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, mul_neg_one]
  rw [hκ]
  -- The two tangents supply two dilation factors and the Cauchy denominator cancels one.
  calc
    _ = (-(q * Real.pi / Complex.sin (Real.pi * s)) / (z - w') / (2 * Real.pi) ^ 2 * A) *
          (q * q⁻¹) * (-Complex.I ^ 2) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
        ring
    _ = _ := by
      rw [mul_inv_cancel₀ (inv_ne_zero hα), Complex.I_sq, neg_neg, mul_one, mul_one]

private theorem norm_steep_airy_prefactor_le (α : PositiveTime) (r r' y : ℝ) :
    ‖steepAiryPrefactor α r r' y‖ ≤
      (α.1⁻¹ * Real.pi) / (α.1 / 2) / (2 * Real.pi) ^ 2 := by
  have hden : α.1 / 2 ≤ ‖verticalPoint (α.1 / 4) y - verticalPoint (-α.1 / 4) r'‖ := by
    have hre : (verticalPoint (α.1 / 4) y - verticalPoint (-α.1 / 4) r').re = α.1 / 2 := by
      simp only [verticalPoint, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      ring
    rw [← hre]
    exact Complex.re_le_norm _
  have hm : ‖airyMellinFactor α 0 r y‖ ≤ α.1⁻¹ * Real.pi := by
    simpa only [mul_zero, zero_div, Real.exp_zero, mul_one] using norm_airy_mellin_le α 0 r y
  unfold steepAiryPrefactor
  rw [norm_div, norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le]
  exact div_le_div_of_nonneg_right (div_le_div₀ (by have h : 0 < α.1 := α.2; positivity) hm
    (div_pos α.2 two_pos) hden) (sq_nonneg _)

private theorem steep_airy_limit_integrand (d S : PositiveTime) (r r' y : ℝ) :
    let α := bcfAiryScale d
    let w := verticalPoint (-α.1 / 4) r
    let z := verticalPoint (α.1 / 4) y
    steepAiryPrefactor α r r' y *
      (Complex.exp (-(w ^ 3) / 3 - (Real.log S.1 : ℂ) * (α.1 : ℂ)⁻¹ * w) *
        (Complex.exp (-(z ^ 3) / 3 - (Real.log S.1 : ℂ) * (α.1 : ℂ)⁻¹ * z))⁻¹) =
      airyCdrpContourIntegrand α (bcfAiryThreshold d S) r r' y := by
  intro α w z
  let q : ℂ := (α.1 : ℂ)⁻¹
  have hα : (α.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.2.ne'
  have hb : ((-α.1 * bcfAiryThreshold d S : ℝ) : ℂ) = (Real.log S.1 : ℂ) := by
    change ((-α.1 * (-Real.log S.1 / α.1) : ℝ) : ℂ) = _
    push_cast
    field_simp
  have hs : z - w = verticalPoint (α.1 / 2) (y - r) := by
    simp only [z, w, verticalPoint, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have he : -(w ^ 3) / 3 - (Real.log S.1 : ℂ) * q * w -
      (-(z ^ 3) / 3 - (Real.log S.1 : ℂ) * q * z) =
      (z ^ 3 - w ^ 3) / 3 + q * verticalPoint (α.1 / 2) (y - r) * (Real.log S.1 : ℂ) := by
    rw [← hs]
    ring
  rw [← div_eq_mul_inv, ← Complex.exp_sub, he, Complex.exp_add]
  have hm : airyMellinFactor α (bcfAiryThreshold d S) r y =
      airyMellinFactor α 0 r y *
        Complex.exp (q * verticalPoint (α.1 / 2) (y - r) * (Real.log S.1 : ℂ)) := by
    unfold airyMellinFactor
    simp only [q, verticalPoint, hb, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring
  change _ = (-airyMellinFactor α (bcfAiryThreshold d S) r y) *
    Complex.exp ((z ^ 3 - w ^ 3) / 3) / (z - verticalPoint (-α.1 / 4) r') / (2 * Real.pi) ^ 2
  rw [hm]
  unfold steepAiryPrefactor
  change (-airyMellinFactor α 0 r y) / (z - verticalPoint (-α.1 / 4) r') / (2 * Real.pi) ^ 2 * _ = _
  ring

section

/-- The approved entrywise adaptation of BCF `PFPropPtConvKPZ` and `PFeqKPZtilde`.
Each entry of the pulled-back steep kernel tends to its Airy contour entry on the same
real carrier. -/
theorem bcf_steep_kernel_tendsto (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop)
    (hscale : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1))
    (hcritical : ∀ᶠ N : ℕ in atTop,
      (bcfTime d N).1 = ((N : ℝ) + 1) * (deriv Complex.digamma (θ N).1).re)
    (harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2) :
  let σScale : PositiveTime := ⟨(bcfAiryScale d).1⁻¹, inv_pos.mpr (bcfAiryScale d).2⟩
  let α := bcfAiryScale d
  let b := bcfAiryThreshold d S
  ∃ hN : ∀ N r r', Integrable (bcfSteepVerticalIntegrand N (bcfTime d N)
        (bcfArgument d S N) (θ N) σScale r r'),
  ∃ hA : ∀ r r', Integrable (airyCdrpContourIntegrand α b r r'),
    Measurable (fun p : ℝ × ℝ => airyCdrpContourKernel α b hA p.1 p.2) ∧
    ∀ r r', Tendsto (fun N => bcfSteepKernel N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale (hN N) r r') atTop (𝓝 (airyCdrpContourKernel α b hA r r')) := by
  intro σScale α b
  -- The finite deformation and Airy factorization provide the integrability witnesses.
  have hN (N : ℕ) : ∀ r r', Integrable (bcfSteepVerticalIntegrand N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale r r') := by
    obtain ⟨h, _⟩ := bcf_ocy_steep_fredholm_identity N (bcfTime d N) (bcfArgument d S N) (θ N) σScale
    exact h
  obtain ⟨hA, _, _, _, _⟩ := airy_contour_fredholm_eq_half_line α b
  refine ⟨hN, hA, ?_, ?_⟩
  · -- Joint measurability passes to the parameterized integral.
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        airyCdrpContourIntegrand α b p.1.1 p.1.2 p.2) := by
      unfold airyCdrpContourIntegrand airyMellinFactor
      dsimp only
      fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  intro r r'
  let F N := bcfSteepVerticalIntegrand N (bcfTime d N) (bcfArgument d S N) (θ N) σScale r r'
  let W N z := bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N) ((θ N).1 + (σScale.1 : ℂ) * z)
  let L (z : ℂ) := Complex.exp (-(z ^ 3) / 3 - (Real.log S.1 : ℂ) * (σScale.1 : ℂ) * z)
  let w := verticalPoint (-α.1 / 4) r
  let z := verticalPoint (α.1 / 4)
  have hr := eventually_steep_center θ hθ (σScale.1 * r)
  have hr' := eventually_steep_center θ hθ (σScale.1 * r')
  -- The critical-point expansion gives the cubic limits at the fixed contour points.
  have hlocal (v : ℂ) : Tendsto (fun N => W N v) atTop (𝓝 (L v)) :=
    bcf_steep_weight_local_tendsto d S θ hθ hscale hcritical harg v
  have heq : ∀ᶠ N in atTop, ∀ y, F N y =
      steepAiryPrefactor α r r' y * (W N w * (W N (z y))⁻¹) := by
    filter_upwards [hr, hr'] with N hc hc'
    exact fun y => steep_center_integrand N (bcfTime d N) (bcfArgument d S N) (θ N) α r r' y hc hc'
  have hpoint (y : ℝ) :
      Tendsto (fun N => F N y) atTop (𝓝 (airyCdrpContourIntegrand α b r r' y)) := by
    have hl := ((hlocal w).mul ((hlocal (z y)).inv₀ (Complex.exp_ne_zero _))).const_mul
      (steepAiryPrefactor α r r' y)
    have hlim := steep_airy_limit_integrand d S r r' y
    have hlim' : steepAiryPrefactor α r r' y * (L w * (L (z y))⁻¹) =
        airyCdrpContourIntegrand α b r r' y := by
      simpa only [L, σScale, w, z, α, b, Complex.ofReal_inv] using hlim
    rw [hlim'] at hl
    exact hl.congr' (heq.mono fun N h => (h y).symm)
  -- The approved whole-line argument replaces the tail, growing central interval,
  -- and limiting-integral extension estimates in BCF 1752–1806. The bounded
  -- pulled-back prefactor and the Gaussian from `bcf_steep_vertical_weight_bound`
  -- justify dominated convergence on the whole line.
  obtain ⟨C, _, a, ha, hvertical⟩ := bcf_steep_vertical_weight_bound d S θ hθ hscale hcritical harg
  let B := ‖L w‖ + 1
  let D := (α.1⁻¹ * Real.pi) / (α.1 / 2) / (2 * Real.pi) ^ 2
  let G (y : ℝ) := (D * (B * C)) * Real.exp (-(a * σScale.1 ^ 2) * y ^ 2)
  have hσ : 0 < σScale.1 := σScale.2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg : Integrable G := (integrable_exp_neg_mul_sq (mul_pos ha (sq_pos_of_ne_zero hσ.ne'))).const_mul _
  have houter : ∀ᶠ N in atTop, ‖W N w‖ ≤ B :=
    ((hlocal w).norm.eventually_lt_const (lt_add_one ‖L w‖)).mono fun _ h => h.le
  have hbound : ∀ᶠ N in atTop, ∀ y, ‖F N y‖ ≤ G y := by
    filter_upwards [heq, houter, hvertical] with N hN' hw hz
    intro y
    have hz' : (θ N).1 + (σScale.1 : ℂ) * z y =
        verticalPoint ((θ N).1 + 1 / 4) (σScale.1 * y) := by
      have hα : ((bcfAiryScale d).1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bcfAiryScale d).2.ne'
      dsimp only [z, verticalPoint, σScale, α]
      push_cast
      field_simp
      ring
    have hGaussian : ‖(W N (z y))⁻¹‖ ≤ C * Real.exp (-(a * σScale.1 ^ 2) * y ^ 2) := by
      dsimp only [W]
      rw [hz', show -(a * σScale.1 ^ 2) * y ^ 2 = -a * (σScale.1 * y) ^ 2 by ring]
      simpa only [Nat.cast_one, verticalPoint] using hz 1 (by simp) (σScale.1 * y)
    rw [hN' y, norm_mul, norm_mul]
    calc
      _ ≤ D * (B * (C * Real.exp (-(a * σScale.1 ^ 2) * y ^ 2))) :=
        mul_le_mul (norm_steep_airy_prefactor_le α r r' y)
          (mul_le_mul hw hGaussian (norm_nonneg _) hB) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (le_trans (norm_nonneg _) (norm_steep_airy_prefactor_le α r r' y))
      _ = G y := by dsimp only [G]; ring
  have hintegral : Tendsto (fun N => ∫ y, F N y) atTop
      (𝓝 (∫ y, airyCdrpContourIntegrand α b r r' y)) :=
    tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall fun N => (hN N r r').aestronglyMeasurable)
      (hbound.mono fun _ h => Eventually.of_forall h) hg (Eventually.of_forall hpoint)
  -- The central segment has no crossed positive poles, so the residue row vanishes.
  have hres : ∀ᶠ N in atTop, bcfSteepResidueRow N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale r r' = 0 := by
    filter_upwards [hr] with N hc
    have hv := (steep_center (θ N) _ hc).1
    have hzero : bcfSteepPoleCount (θ N).1 (bcfSteepChart (θ N) (σScale.1 * r)).re = 0 := by
      rw [hv]
      simpa only [verticalPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero] using (steep_center_poles (θ N).1).1
    simp only [bcfSteepResidueRow, hzero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, zero_mul, zero_div]
  refine hintegral.congr' ?_
  filter_upwards [hres] with N h
  simp only [bcfSteepKernel, h, add_zero, F]

end

end
end KPZErgodicity.GridTail
