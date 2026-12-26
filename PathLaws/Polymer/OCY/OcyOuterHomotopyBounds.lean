module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import PathLaws.Whittaker.GammaStrip

@[expose] public section

/-! Fixed-height outer contour estimates for the deformation in BCF `PFeqCwKPZ`
and Astra §6. -/

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY


private theorem bcfCutoffHomotopy_im (θ : Ici (1 : ℝ)) (a y : ℝ) :
    (bcfCutoffHomotopy θ a y).im = y := by
  simp only [bcfCutoffHomotopy, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add]

/-- For the deformation in Astra §6, the auxiliary right-hand line and shared
inner strip give a uniform Cauchy gap in a neighborhood of each outer contour.
BCF `PFeqCwKPZ` supplies the steep endpoint geometry. -/
theorem bcf_open_homotopy_uniform_gap (θ : Ici (1 : ℝ)) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ ∃ ρ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ y y' : ℝ, ∀ v v' : ℂ,
      ‖v - bcfCutoffHomotopy θ a y‖ ≤ ρ →
      ‖v' - bcfCutoffHomotopy θ a y'‖ ≤ ρ →
      (v.im ≠ 0 ∨ 0 < v.re) ∧
      ∀ s : ℂ, ((bcfCutoffHomotopy θ a y + s).re = θ.1 + 1 ∨
        (1 / 2 ≤ s.re ∧ |s.im| ≤ δ)) → ρ ≤ ‖v + s - v'‖ := by
  let L := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
  let A (y : ℝ) := min |y| θ.1
  let Q (t : ℝ) := min (Real.sqrt (θ.1 ^ 2 - t ^ 2)) (θ.1 - 1 / 4)
  let T (y : ℝ) := max (|y| - θ.1) 0
  let x (a y : ℝ) := (bcfCutoffHomotopy θ a y).re
  have hθ : 1 ≤ θ.1 := θ.2
  have hL : 0 ≤ L := by
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 8)
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8)
      (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    exact div_nonneg hc.le hs.le
  have hreal (a y : ℝ) : x a y =
      (1 - a) * (1 - L * |y|) + a * (Q (A y) - T y) := by
    simp only [x, bcfCutoffHomotopy, L, A, Q, T, bcfSteepContour, Complex.add_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  -- The capped circular graph is uniformly continuous on the compact height interval.
  have hA (y : ℝ) : A y ∈ Icc 0 θ.1 :=
    ⟨le_min (abs_nonneg _) (zero_le_one.trans hθ), min_le_right _ _⟩
  have hQ : Continuous Q := by unfold Q; fun_prop
  obtain ⟨η₀, hη₀, hq⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hQ.continuousOn) (1 / 8) (by norm_num)
  let η := min η₀ (1 / (16 * (L + 1)))
  have hη : 0 < η := lt_min hη₀ (by positivity)
  let δ := η / 2
  let ρ := min δ (1 / 4) / 4
  have hρ : 0 < ρ := div_pos (lt_min (half_pos hη) (by norm_num)) (by norm_num)
  have hηle : η ≤ 1 / 16 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < 16 * (L + 1))).2 ?_)
    linarith only [hL]
  -- The remaining height terms are Lipschitz, so one modulus works for every a.
  have hclose (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (y y' : ℝ) (hy : |y - y'| < η) :
      |x a y - x a y'| < 1 / 4 := by
    have hAbs := abs_abs_sub_abs_le_abs_sub y y'
    have hAl : |A y - A y'| ≤ |y - y'| := by
      refine (abs_min_sub_min_le_max |y| θ.1 |y'| θ.1).trans ?_
      simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (|y| - |y'|))] using hAbs
    have hTl : |T y - T y'| ≤ |y - y'| :=
      (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [T, sub_sub_sub_cancel_right] using hAbs)
    have hQl := hq (A y) (hA y) (A y') (hA y') (by
      rw [Real.dist_eq]
      exact hAl.trans_lt (hy.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at hQl
    have hleft : L * |(|y| - |y'|)| < 1 / 4 := by
      have hb : |y - y'| * (16 * (L + 1)) < 1 :=
        (lt_div_iff₀ (by positivity)).mp (hy.trans_le (min_le_right _ _))
      have ha' := mul_le_mul_of_nonneg_left hAbs hL
      nlinarith only [hb, ha', abs_nonneg (y - y')]
    have hright : |Q (A y) - Q (A y')| + |T y - T y'| < 1 / 4 := by
      linarith only [hQl, hTl, hy, hηle]
    rw [hreal, hreal, show
      (1 - a) * (1 - L * |y|) + a * (Q (A y) - T y) -
        ((1 - a) * (1 - L * |y'|) + a * (Q (A y') - T y')) =
      (1 - a) * (-(L * (|y| - |y'|))) +
        a * ((Q (A y) - Q (A y')) - (T y - T y')) by ring]
    calc
      _ ≤ (1 - a) * (L * |(|y| - |y'|)|) +
          a * (|Q (A y) - Q (A y')| + |T y - T y'|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg ha.1,
          abs_neg, abs_mul, abs_of_nonneg hL]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (abs_sub (Q (A y) - Q (A y')) (T y - T y')) ha.1)
      _ < 1 / 4 := by
        have hmin : max (L * |(|y| - |y'|)|)
            (|Q (A y) - Q (A y')| + |T y - T y'|) < 1 / 4 := max_lt hleft hright
        have h₀ := mul_le_mul_of_nonneg_left (le_max_left
          (L * |(|y| - |y'|)|) (|Q (A y) - Q (A y')| + |T y - T y'|))
          (sub_nonneg.mpr ha.2)
        have h₁ := mul_le_mul_of_nonneg_left (le_max_right
          (L * |(|y| - |y'|)|) (|Q (A y) - Q (A y')| + |T y - T y'|)) ha.1
        linarith only [h₀, h₁, hmin]
  -- Both graph endpoints lie to the left of the shared right line.
  have hupper (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (y : ℝ) : x a y ≤ θ.1 := by
    have hr : Q (A y) - T y ≤ θ.1 := by
      dsimp only [Q, T]
      linarith only [min_le_right (Real.sqrt (θ.1 ^ 2 - A y ^ 2)) (θ.1 - 1 / 4),
        le_max_right (|y| - θ.1) (0 : ℝ)]
    have hl : 1 - L * |y| ≤ θ.1 := by linarith only [hθ, mul_nonneg hL (abs_nonneg y)]
    rw [hreal]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left hr ha.1]
  have hδle : δ ≤ 1 / 8 := by dsimp only [δ]; linarith only [hηle]
  refine ⟨δ, half_pos hη, hδle, ρ, hρ, fun a ha y y' v v' hv hv' => ⟨?_, fun s hs => ?_⟩⟩
  · -- A nearby point at imaginary height zero still has positive real part.
    by_cases him : v.im = 0
    · right
      have h0 : 3 / 4 ≤ x a 0 := by
        rw [hreal]
        have hQ0 : Q (A 0) = θ.1 - 1 / 4 := by
          simp only [A, abs_zero, min_eq_left (zero_le_one.trans hθ), Q, zero_pow
            (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq (zero_le_one.trans hθ)]
          exact min_eq_right (by linarith)
        have hT0 : T 0 = 0 := by simp [T, max_eq_right (show -θ.1 ≤ 0 by linarith)]
        rw [hQ0, hT0]
        simp only [abs_zero, mul_zero, sub_zero]
        nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr hθ), ha.2]
      have hy : |y| ≤ ρ := by
        have hh := (Complex.abs_im_le_norm (v - bcfCutoffHomotopy θ a y)).trans hv
        rwa [Complex.sub_im, him, bcfCutoffHomotopy_im, zero_sub, abs_neg] at hh
      have hρη : ρ < η := by
        dsimp only [ρ, δ]
        linarith only [min_le_left (η / 2) (1 / 4 : ℝ), hη]
      have hh := hclose a ha y 0 (by rw [sub_zero]; exact hy.trans_lt hρη)
      have hre := (Complex.abs_re_le_norm (v - bcfCutoffHomotopy θ a y)).trans hv
      change |v.re - x a y| ≤ ρ at hre
      have hρsmall : ρ ≤ 1 / 16 := by
        dsimp only [ρ]
        linarith only [min_le_right δ (1 / 4 : ℝ)]
      linarith only [h0, neg_lt_of_abs_lt hh, neg_le_of_abs_le hre, hρsmall]
    · exact Or.inl him
  · -- First bound the denominator on the graphs, then absorb both perturbations.
    let z := bcfCutoffHomotopy θ a y + s - bcfCutoffHomotopy θ a y'
    have hz : min δ (1 / 4) ≤ ‖z‖ := by
      rcases hs with hline | ⟨hlo, hheight⟩
      · have hre : z.re = θ.1 + 1 - x a y' := by
          simp only [z, Complex.sub_re, hline, x]
        exact (min_le_right _ _).trans
          ((by linarith only [hre, hupper a ha y'] : (1 / 4 : ℝ) ≤ z.re).trans
            (Complex.re_le_norm z))
      · by_cases hyy : |y - y'| < η
        · have hre : z.re = x a y - x a y' + s.re := by
            simp only [z, x, Complex.sub_re, Complex.add_re]
            ring
          exact (min_le_right _ _).trans
            ((by linarith only [hre, hlo, neg_lt_of_abs_lt (hclose a ha y y' hyy)] :
              (1 / 4 : ℝ) ≤ z.re).trans (Complex.re_le_norm z))
        · have him : y - y' = z.im + (-s.im) := by
            simp only [z, Complex.sub_im, Complex.add_im, bcfCutoffHomotopy_im]
            ring
          have habs := abs_add_le z.im (-s.im)
          rw [← him, abs_neg] at habs
          exact (min_le_left _ _).trans
            ((by dsimp only [δ] at hheight ⊢
                 linarith only [habs, hheight, not_lt.mp hyy] : δ ≤ |z.im|).trans
              (Complex.abs_im_le_norm z))
    have hsum : z = (v + s - v') + (-(v - bcfCutoffHomotopy θ a y) +
        (v' - bcfCutoffHomotopy θ a y')) := by dsimp only [z]; ring
    have hb : ‖z‖ ≤ ‖v + s - v'‖ + (‖v - bcfCutoffHomotopy θ a y‖ +
        ‖v' - bcfCutoffHomotopy θ a y'‖) := by
      rw [hsum]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    dsimp only [ρ] at hv hv' hρ ⊢
    linarith only [hz, hb, hv, hv', hρ]

/-- The Euler majorant `PathLaws.Whittaker.gamma_norm_real_shift` bounds Gamma
on the unit strip to which the ray is shifted. -/
private theorem norm_gamma_on_unit_strip :
    ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Icc (1 : ℝ) 2 → ‖Complex.Gamma z‖ ≤ C := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := by
    intro x hx
    exact ((Real.differentiableAt_Gamma fun k hk => by
      have h := hx.1
      rw [hk] at h
      linarith only [h, Nat.cast_nonneg (α := ℝ) k]).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 0 C, le_max_left _ _, fun z hz => ?_⟩
  have hpos : 0 < z.re := zero_lt_one.trans_le hz.1
  have h := PathLaws.Whittaker.gamma_norm_real_shift z.re z.im hpos
  rw [mul_comm Complex.I, Complex.re_add_im, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hpos)] at h
  exact h.trans ((hC (mem_image_of_mem _ hz)).trans (le_max_right _ _))

/-- On the exterior rays in BCF `PFeqCwKPZ`, the numerator Gamma absorbs
any fixed exponential in the outer height. -/
private theorem bcf_gamma_left_ray_exp_bound (θ c : ℝ) :
    ∃ Y ≥ 1, ∃ C ≥ 0, ∀ v : ℂ, v.re ≤ θ - |v.im| → Y ≤ |v.im| →
      ‖Complex.Gamma v‖ * Real.exp (c * |v.im|) ≤ C := by
  obtain ⟨C, hC, hΓ⟩ := norm_gamma_on_unit_strip
  let Y := max (1 + 2 * |θ|) (Real.exp (2 * max c 0))
  refine ⟨Y, (by linarith only [abs_nonneg θ] : 1 ≤ 1 + 2 * |θ|).trans (le_max_left _ _),
    C, hC, fun v hv hy => ?_⟩
  let y := |v.im|
  have hθy : 1 + 2 * |θ| ≤ y := (le_max_left _ _).trans hy
  have hy₀ : 1 ≤ y := by linarith only [hθy, abs_nonneg θ]
  have hypos : 0 < y := zero_lt_one.trans_le hy₀
  -- Shift right by the least integer that reaches real part one.
  let m := ⌈1 - v.re⌉₊
  have hleft := Nat.le_ceil (1 - v.re)
  have hx : 0 ≤ 1 - v.re := by
    change v.re ≤ θ - y at hv
    linarith only [hθy, hv, le_abs_self θ, abs_nonneg θ]
  have hright := Nat.ceil_lt_add_one hx
  have hmy : y / 2 ≤ (m : ℝ) := by
    change v.re ≤ θ - y at hv
    change 1 - v.re ≤ (m : ℝ) at hleft
    linarith only [hleft, hv, hθy, le_abs_self θ]
  -- Each recurrence factor contributes at least the absolute imaginary height.
  have hz (n : ℕ) : ‖Complex.Gamma v‖ * y ^ n ≤ ‖Complex.Gamma (v + n)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have him : (v + (n : ℂ)).im = v.im := by simp
      have hnorm : y ≤ ‖v + (n : ℂ)‖ := by
        simpa only [him, y] using Complex.abs_im_le_norm (v + (n : ℂ))
      have hn : v + (n : ℂ) ≠ 0 := norm_pos_iff.mp (hypos.trans_le hnorm)
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul, pow_succ,
        ← mul_assoc, mul_comm ‖v + (n : ℂ)‖]
      exact mul_le_mul ih hnorm hypos.le (norm_nonneg _)
  have hzre : (v + (m : ℂ)).re ∈ Icc (1 : ℝ) 2 := by
    simp only [mem_Icc, Complex.add_re, Complex.natCast_re, m]
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  -- The shift grows at least linearly in height, so its powers absorb the exponential.
  have hlog : 2 * max c 0 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos (2 * max c 0)) ((le_max_right _ _).trans hy)
    rwa [Real.log_exp] at h
  have hc : c * y ≤ (m : ℝ) * Real.log y := calc
    _ ≤ max c 0 * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hypos.le
    _ = (y / 2) * (2 * max c 0) := by ring
    _ ≤ _ := mul_le_mul hmy hlog (mul_nonneg (by norm_num) (le_max_right c 0)) (Nat.cast_nonneg _)
  have he : Real.exp (c * y) ≤ y ^ m := by
    have h := Real.exp_le_exp.mpr hc
    rwa [Real.exp_nat_mul, Real.exp_log hypos] at h
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
    ((hz m).trans (hΓ _ hzre))

/-- The estimate `PathLaws.Whittaker.reciprocal_gamma_strip` gives a purely
exponential envelope on a fixed vertical line. -/
private theorem norm_inv_gamma_on_vertical_line (A : ℝ) :
    ∃ C ≥ 0, ∃ K : ℝ, ∀ z : ℂ, z.re = A →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (K * |z.im|) := by
  obtain ⟨C, M, hC, hΓ⟩ := PathLaws.Whittaker.reciprocal_gamma_strip A A
  refine ⟨C, hC.le, (M : ℝ) + Real.pi / 2, fun z hz => ?_⟩
  -- Bound the polynomial factor by an exponential in the same height.
  have hpow : (1 + |z.im|) ^ M ≤ Real.exp ((M : ℝ) * |z.im|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp _) _
  calc
    _ ≤ C * (1 + |z.im|) ^ M * Real.exp (Real.pi * |z.im| / 2) := hΓ z hz.ge hz.le
    _ ≤ C * Real.exp ((M : ℝ) * |z.im|) * Real.exp (Real.pi * |z.im| / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The centered phase on the vertical line has a negative inner square and
at most linear growth in the outer height, as needed for BCF `PFeqCwKPZ`. -/
private theorem bcf_ray_vertical_phase_le (θ A : ℝ) (v s : ℂ)
    (hy : θ ≤ |v.im|) (hv : v.re ≤ θ - |v.im|)
    (hs : (v + s).re = A) :
    (v * s + s ^ 2 / 2).re ≤ A ^ 2 / 2 + θ * |v.im| - (v + s).im ^ 2 / 2 := by
  -- The outer ray bounds the square of the real part from below.
  have hx : |v.im| - θ ≤ -v.re := by linarith only [hv]
  have hxx := pow_le_pow_left₀ (sub_nonneg.mpr hy) hx 2
  have hreal : (v * s + s ^ 2 / 2).re =
      ((v + s).re ^ 2 - (v + s).im ^ 2 - v.re ^ 2 + v.im ^ 2) / 2 := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, pow_two s, Complex.div_ofNat_re]
    ring
  rw [hreal, hs]
  rw [sub_sq, sq_abs, neg_sq] at hxx
  nlinarith only [hxx, sq_nonneg θ]

/-- For the deformation in Astra §6, bound the vertical Gamma amplitude times
the centered phase throughout the region between the ray bounds
`1 - L * |v.im|` and `θ - |v.im|` at large outer height. The latter bound
comes from the steep endpoint in BCF `PFeqCwKPZ`. The Gamma recurrence and
`PathLaws.Whittaker.gamma_norm_real_shift` bound the numerator after shifting
its real part into the interval `[1, 2]`. The estimate
`PathLaws.Whittaker.reciprocal_gamma_strip` controls the denominator on the
vertical line. Together with the phase estimate these give exponential outer
decay and an integrable Gaussian in the inner height. -/
theorem bcf_ray_vertical_amplitude_bound (N : ℕ) (τ u : PositiveTime)
    (θ A L : ℝ) (hθ : 1 ≤ θ) (hA : θ ≤ A) (hL : 0 ≤ L) :
    ∃ Y ≥ θ, ∃ D ≥ 0,
      Integrable (fun t : ℝ => D * Real.exp (-(τ.1 / 4) * t ^ 2)) ∧
      ∀ v z : ℂ, Y ≤ |v.im| → 1 - L * |v.im| ≤ v.re → v.re ≤ θ - |v.im| → z.re = A →
        ‖(Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * (z - v) +
            (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2))‖ ≤
        Real.exp (-|v.im|) * (D * Real.exp (-(τ.1 / 4) * z.im ^ 2)) := by
  have hτ : 0 < τ.1 := τ.2
  -- Choose the numerator decay to absorb the linear outer phase and leave exp(-|v.im|).
  let c := |Real.log u.1| * L + τ.1 * θ + 1
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  obtain ⟨Y, -, G, hG, hGamma⟩ := bcf_gamma_left_ray_exp_bound θ c
  obtain ⟨C, hC, K, hInv⟩ := norm_inv_gamma_on_vertical_line A
  let n : ℝ := (N : ℝ) + 1
  let P := K * n
  let E := |Real.log u.1| * (A - 1) + τ.1 * (A ^ 2 / 2) + P ^ 2 / τ.1
  let D := (G * C) ^ (N + 1) * Real.exp E
  refine ⟨max θ Y, le_max_left _ _, D, by positivity,
    (integrable_exp_neg_mul_sq (div_pos hτ (by norm_num))).const_mul _, ?_⟩
  intro v z hy hvlo hvhi hz
  let s := z - v
  let F := (Real.log u.1 * s + τ.1 * (v * s + s ^ 2 / 2) : ℂ).re
  have hs : v + s = z := by dsimp only [s]; ring
  have hgam : ‖Complex.Gamma v‖ ≤ G * Real.exp (-(c * |v.im|)) := by
    have h := (le_div_iff₀ (Real.exp_pos (c * |v.im|))).2
      (hGamma v hvhi ((le_max_right θ Y).trans hy))
    simpa only [div_eq_mul_inv, Real.exp_neg] using h
  -- Combine the two Gamma bounds before raising the ratio to the given power.
  have hratio : ‖Complex.Gamma v / Complex.Gamma z‖ ^ (N + 1) ≤
      (G * C) ^ (N + 1) * Real.exp (n * (-(c * |v.im|) + K * |z.im|)) := by
    rw [show n = ((N + 1 : ℕ) : ℝ) by simp [n], Real.exp_nat_mul, ← mul_pow, norm_div]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_inv, ← norm_inv, Real.exp_add, show
      G * C * (Real.exp (-(c * |v.im|)) * Real.exp (K * |z.im|)) =
        (G * Real.exp (-(c * |v.im|))) * (C * Real.exp (K * |z.im|)) by ring]
    exact mul_le_mul hgam (hInv z hz) (norm_nonneg _) (by positivity)
  -- Bound the centered quadratic phase and the real logarithmic displacement.
  have hphase := bcf_ray_vertical_phase_le θ A v s ((le_max_left _ _).trans hy) hvhi
    (by rw [hs, hz])
  rw [hs] at hphase
  have hslo : 0 ≤ s.re := by
    simp only [s, Complex.sub_re, hz]
    linarith only [hvhi, hA, abs_nonneg v.im]
  have hshi : s.re ≤ A - 1 + L * |v.im| := by
    simp only [s, Complex.sub_re, hz]
    linarith only [hvlo]
  have hlog := mul_le_mul (le_abs_self (Real.log u.1)) hshi hslo (abs_nonneg _)
  have hF : F ≤ |Real.log u.1| * (A - 1 + L * |v.im|) +
      τ.1 * (A ^ 2 / 2 + θ * |v.im| - z.im ^ 2 / 2) := by
    have hFre : F = Real.log u.1 * s.re + τ.1 * (v * s + s ^ 2 / 2).re := by
      simp only [F, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hFre]
    exact add_le_add hlog (mul_le_mul_of_nonneg_left hphase hτ.le)
  -- Complete the square, keeping half the Gaussian decay in the inner height.
  have hP : P * |z.im| ≤ τ.1 / 4 * z.im ^ 2 + P ^ 2 / τ.1 := by
    apply le_of_mul_le_mul_left ?_ hτ
    rw [mul_add, mul_div_cancel₀ _ hτ.ne']
    have hh := sq_nonneg (τ.1 * |z.im| - 2 * P)
    simp only [sub_sq, mul_pow, sq_abs] at hh
    nlinarith only [hh]
  have hcy : c * |v.im| ≤ n * (c * |v.im|) :=
    le_mul_of_one_le_left (mul_nonneg hc (abs_nonneg _)) (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hexp : n * (-(c * |v.im|) + K * |z.im|) + F ≤
      -|v.im| + (E + -(τ.1 / 4) * z.im ^ 2) := by
    dsimp only [E, P, c] at ⊢ hP hcy
    linarith only [hP, hF, hcy]
  change ‖(Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2))‖ ≤ _
  rw [norm_mul, norm_pow, Complex.norm_exp]
  calc
    _ ≤ (G * C) ^ (N + 1) * Real.exp (n * (-(c * |v.im|) + K * |z.im|) + F) := by
      rw [Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
    _ ≤ (G * C) ^ (N + 1) * Real.exp (-|v.im| + (E + -(τ.1 / 4) * z.im ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (pow_nonneg (mul_nonneg hG hC) _)
    _ = _ := by
      rw [Real.exp_add (-|v.im|), Real.exp_add E]
      dsimp only [D]
      ring

/-- For the endpoint correction in Astra §6, the horizontal connector at a
common ray height has length equal to the absolute homotopy increment times
the horizontal separation of the initial and steep rays. The steep ray comes
from BCF `PFeqCwKPZ`. -/
theorem bcf_ray_connector_length (θ : Ici (1 : ℝ)) (y a b : ℝ) (hy : θ.1 ≤ |y|) :
    let L := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
    ‖bcfCutoffHomotopy θ b y - bcfCutoffHomotopy θ a y‖ =
      |b - a| * abs (θ.1 - 1 + (L - 1) * |y|) := by
  intro L
  have hθ : 1 ≤ θ.1 := θ.2
  have hθ' : 0 ≤ θ.1 - 1 / 4 := by linarith only [hθ]
  have hsteep : (bcfSteepContour θ y).re = θ.1 - |y| := by
    simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, min_eq_right hy, sub_self, Real.sqrt_zero,
      min_eq_left hθ', max_eq_left (sub_nonneg.mpr hy), zero_sub, neg_sub]
  have hreal (t : ℝ) : (bcfCutoffHomotopy θ t y).re =
      (1 - t) * (1 - L * |y|) + t * (θ.1 - |y|) := by
    simp only [bcfCutoffHomotopy, L, hsteep, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  -- At a common height, the imaginary parts cancel and only the interpolation changes.
  have hd : bcfCutoffHomotopy θ b y - bcfCutoffHomotopy θ a y =
      (((b - a) * (θ.1 - 1 + (L - 1) * |y|) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, hreal]
      ring
    · simp only [Complex.sub_im, bcfCutoffHomotopy_im, sub_self, Complex.ofReal_im]
  rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_mul]

end KPZErgodicity.GridTail
