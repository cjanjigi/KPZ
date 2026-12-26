module

public import PathLaws.Analysis.ContourShiftAux
public import PathLaws.Polymer.OCY.OcyHomotopyKernel
public import PathLaws.Polymer.OCY.OcyMellinResidues

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem mellin_sine_zero {s : ℂ} (h : Complex.sin (Real.pi * s) = 0) :
    ∃ j : ℤ, s = (j : ℂ) := by
  obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.mp h
  exact ⟨j, mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (hj.trans (mul_comm _ _))⟩

private theorem mellin_amplitude_differentiable (N : ℕ) (τ u : PositiveTime)
    (v v' : ℂ) {s : ℂ} (hden : v + s - v' ≠ 0) :
    DifferentiableAt ℂ (fun w =>
      (Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) /
      (v + w - v')) s := by
  simp only [div_eq_mul_inv]
  have hInv := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const v)
  have hpart := ((differentiable_const (c := Complex.Gamma v)).mul hInv).pow (N + 1)
  have hden' : DifferentiableAt ℂ (fun w => (v + w - v')⁻¹) s := by
    fun_prop (disch := exact hden)
  exact ((hpart s).mul (by fun_prop)).mul hden'

private theorem mellin_as_sine (N : ℕ) (τ u : PositiveTime) (v v' s : ℂ) :
    bcfUnparametrizedIntegrand N τ u v v' s =
      (-(Real.pi : ℂ) / Complex.sin (Real.pi * s)) *
      ((Complex.Gamma v / Complex.Gamma (s + v)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)) /
        (v + s - v')) := by
  have hreflect : Complex.Gamma (-s) * Complex.Gamma (1 + s) =
      -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
    rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg,
      div_neg, neg_div]
  rw [bcfUnparametrizedIntegrand, hreflect]
  ring

private theorem mellin_local_numerator (N : ℕ) (τ u : PositiveTime) (v v' : ℂ) (k : ℕ)
    (hden : v + (k : ℂ) - v' ≠ 0) :
    ∃ g : ℂ → ℂ, g k = -bcfSteepResidue N τ u v v' k ∧
      (∀ᶠ z in 𝓝 (k : ℂ), DifferentiableAt ℂ g z) ∧
      ∀ᶠ z in 𝓝[≠] (k : ℂ), bcfUnparametrizedIntegrand N τ u v v' z = g z / (z - k) := by
  let sine (z : ℂ) := Complex.sin (Real.pi * z)
  let D := dslope sine (k : ℂ)
  let A (z : ℂ) := (Complex.Gamma v / Complex.Gamma (z + v)) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * z + (τ.1 : ℂ) * (v * z + z ^ 2 / 2)) / (v + z - v')
  let g (z : ℂ) := (-(Real.pi : ℂ) / D z) * A z
  have hs : sine k = 0 := by
    simpa only [sine, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      mul_comm Real.pi, Complex.ofReal_zero] using congrArg Complex.ofReal (Real.sin_nat_mul_pi k)
  have hc : Complex.cos (Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one, mul_comm Real.pi] using
      congrArg Complex.ofReal (Real.cos_nat_mul_pi k)
  have hlinear : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) Real.pi k := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (k : ℂ)).const_mul (Real.pi : ℂ)
  have hderiv : HasDerivAt sine ((-1 : ℂ) ^ k * Real.pi) k := by
    simpa only [Function.comp_def, hc, sine] using
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * k)).comp (k : ℂ) hlinear
  have hDs : D k = (-1 : ℂ) ^ k * Real.pi := by
    rw [show D (k : ℂ) = dslope sine (k : ℂ) (k : ℂ) from rfl, dslope_same, hderiv.deriv]
  have hD : Differentiable ℂ D := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2
      (show DifferentiableOn ℂ sine univ by unfold sine; fun_prop)
  have hDnz : D k ≠ 0 := by
    rw [hDs]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlocal : ∀ᶠ z in 𝓝 (k : ℂ), D z ≠ 0 ∧ v + z - v' ≠ 0 :=
    ((hD.continuous.continuousAt).eventually_ne hDnz).and
      ((show ContinuousAt (fun z : ℂ => v + z - v') (k : ℂ) by fun_prop).eventually_ne hden)
  have hdg : ∀ᶠ z in 𝓝 (k : ℂ), DifferentiableAt ℂ g z :=
    hlocal.mono fun z hz => ((differentiableAt_const _).div (hD z) hz.1).mul
      (mellin_amplitude_differentiable N τ u v v' hz.2)
  have hformula (z : ℂ) (hn : z ≠ k) :
      bcfUnparametrizedIntegrand N τ u v v' z = g z / (z - k) := by
    have hfac : sine z = D z * (z - k) := by
      rw [show D z = dslope sine (k : ℂ) z from rfl, dslope_of_ne _ hn, slope_def_field,
        hs, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
    rw [mellin_as_sine, show Complex.sin (Real.pi * z) = sine z from rfl, hfac]
    simp only [g, A, div_mul_eq_div_div]
    ring
  have hpunct : ∀ᶠ z in 𝓝[≠] (k : ℂ),
      bcfUnparametrizedIntegrand N τ u v v' z = g z / (z - k) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hformula z hz
  refine ⟨g, ?_, hdg, hpunct⟩
  -- On a small disk Cauchy's formula identifies the numerator with the
  -- counterclockwise circle integral. BCF's clockwise circle changes the sign.
  obtain ⟨ε, hε, hdisc⟩ := Metric.mem_nhds_iff.mp hdg
  have hn : 0 < ‖v + (k : ℂ) - v'‖ := norm_pos_iff.mpr hden
  let ρ := min (ε / 2) (min (1 / 2) (‖v + (k : ℂ) - v'‖ / 2))
  have hρ : 0 < ρ := lt_min (half_pos hε) (lt_min (by norm_num) (half_pos hn))
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hρ₁ : ρ < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hρ₂ : ρ < ‖v + (k : ℂ) - v'‖ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hn)
  have hdiff (z : ℂ) (hz : z ∈ Metric.closedBall (k : ℂ) ρ) : DifferentiableAt ℂ g z :=
    hdisc (Metric.closedBall_subset_ball hρε hz)
  have hcircle :
      (∮ z in C((k : ℂ), ρ), bcfUnparametrizedIntegrand N τ u v v' z) =
        (2 * Real.pi * Complex.I : ℂ) • g k := calc
    _ = ∮ z in C((k : ℂ), ρ), (z - (k : ℂ))⁻¹ • g z := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      have hz' : z ≠ (k : ℂ) := by
        intro he
        rw [he, Metric.mem_sphere, dist_self] at hz
        exact hρ.ne' hz.symm
      rw [hformula z hz', smul_eq_mul, div_eq_mul_inv, mul_comm]
    _ = _ := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      hρ countable_empty (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hdiff z (Metric.ball_subset_closedBall hz.1))
  have hκ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hclock := (bcf_clockwise_mellin_residue N τ u v v' k ρ hρ hρ₁ hρ₂).2
  change -((2 * Real.pi * Complex.I : ℂ)⁻¹ *
    (∮ z in C((k : ℂ), ρ), bcfUnparametrizedIntegrand N τ u v v' z)) =
      bcfSteepResidue N τ u v v' k at hclock
  rw [hcircle, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul] at hclock
  exact neg_eq_iff_eq_neg.mp hclock

private theorem steep_chart_re_le (θ : Ici (1 : ℝ)) (r : ℝ) :
    (bcfSteepChart θ r).re ≤ θ.1 - 1 / 4 := by
  rw [(bcf_steep_chart_geometry θ).1 r]
  simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact (sub_le_self _ (le_max_right _ _)).trans (min_le_right _ _)

/-- In BCF `eq5.11`, move the vertical tails of the common detour using
`bcf_homotopy_integral_eq_fixed_detour`. The remaining finite rectangle
adds the clockwise residues, with pole locations from `bcf_steep_line_selection`. -/
theorem bcf_steep_detour_eq_vertical_add_residues (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (δ : ℝ) (hδ : 0 < δ) (r r' : ℝ)
    (hstrip : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ →
      bcfSteepChart θ r + s - bcfSteepChart θ r' ≠ 0) :
    let v := bcfSteepChart θ r
    let v' := bcfSteepChart θ r'
    let B := θ.1 + (bcfSteepLineIndex θ.1 v.re : ℝ) / 4 - v.re
    let F (y : ℝ) := bcfUnparametrizedIntegrand N τ u v v' ((B : ℂ) + y * Complex.I)
    Integrable F ∧ Integrable (bcfHomotopyIntegrand N τ u θ δ v v') ∧
      (∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) =
        Complex.I * (∫ y, F y) / (2 * Real.pi * Complex.I) +
          ∑ k ∈ Finset.Icc 1 (bcfSteepPoleCount θ.1 v.re), bcfSteepResidue N τ u v v' k := by
  classical
  intro v v' B F
  let ℓ := bcfSteepPoleCount θ.1 v.re
  let p := bcfSteepLineIndex θ.1 v.re
  have hv : v.re ≤ θ.1 - 1 / 4 := steep_chart_re_le θ r
  have hv' : v'.re ≤ θ.1 - 1 / 4 := steep_chart_re_le θ r'
  obtain ⟨hp, hlo, hhi, _⟩ := bcf_steep_line_selection θ.1 v.re hv
  change p = 1 ∨ p = 2 at hp
  change v.re + (ℓ : ℝ) + 1 / 8 ≤ θ.1 + (p : ℝ) / 4 at hlo
  change θ.1 + (p : ℝ) / 4 + 1 / 8 ≤ v.re + ((ℓ + 1 : ℕ) : ℝ) at hhi
  push_cast at hhi
  -- At the quarter-line equality with the left edge would give an integer-free
  -- zero-width rectangle. Handle that case using the same five-piece formula.
  have hquarter : (1 : ℝ) / 4 ≤ (p : ℝ) / 4 := by
    rcases hp with hp | hp <;> norm_num [hp]
  have hB : 1 / 2 ≤ B := by change _ ≤ θ.1 + (p : ℝ) / 4 - v.re; linarith only [hquarter, hv]
  have hline : v'.re < v.re + B := by change v'.re < v.re + (θ.1 + (p : ℝ) / 4 - v.re); linarith only [hv', hquarter]
  have hcommon : v'.re < θ.1 + 1 := by linarith only [hv']
  have hA : 1 / 2 < θ.1 + 1 - v.re := by linarith only [hv]
  let R := θ.1 + 1 - v.re
  have hBR : B ≤ R := by
    change θ.1 + (p : ℝ) / 4 - v.re ≤ θ.1 + 1 - v.re
    rcases hp with hp | hp <;> norm_num [hp]
  -- Shift both tails from the common line. The Gaussian strip estimates in
  -- `bcf_detour_right_shift` control the two connectors at infinity.
  obtain ⟨hdetour, _, _, _, _, _, heq⟩ :=
    bcf_homotopy_integral_eq_fixed_detour N τ u θ δ R v v' hδ hA hA
      (hline.trans_le (add_le_add_right hBR _)) hcommon hstrip
  obtain ⟨hpieces, hshift⟩ := bcf_detour_right_shift N τ u v v' B R δ hB hBR
    hδ (sub_pos.mpr hline) (fun s hs hi => hstrip s hs.1 (abs_le.mpr hi))
  dsimp only at hshift heq
  rw [hshift] at heq
  obtain ⟨hneg, _, hleft, _, hpos⟩ := hpieces B ⟨le_rfl, hBR⟩
  let S := Finset.Icc 1 ℓ
  let e : ℕ ↪ ℂ := ⟨fun k => k, fun _ _ h => Nat.cast_injective h⟩
  have hupper : B + 1 / 8 ≤ (ℓ : ℝ) + 1 := by
    change θ.1 + (p : ℝ) / 4 - v.re + 1 / 8 ≤ _
    linarith only [hhi]
  have hlower : (ℓ : ℝ) + 1 / 8 ≤ B := by change _ ≤ θ.1 + (p : ℝ) / 4 - v.re; linarith only [hlo]
  have hnorm : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- The two vertical pieces and the middle interval partition the real line.
  have finish (hmid : IntervalIntegrable F volume (-δ) δ)
      (hrectangle :
        (∫ x in (1 / 2 : ℝ)..B,
          bcfUnparametrizedIntegrand N τ u v v' (x + (-δ : ℝ) * Complex.I)) -
        (∫ x in (1 / 2 : ℝ)..B,
          bcfUnparametrizedIntegrand N τ u v v' (x + (δ : ℝ) * Complex.I)) +
        Complex.I * (∫ y in (-δ)..δ, F y) -
        Complex.I * (∫ y in (-δ)..δ,
          bcfUnparametrizedIntegrand N τ u v v' (((1 / 2 : ℝ) : ℂ) + y * Complex.I)) =
          (2 * Real.pi * Complex.I) * -(∑ k ∈ S, bcfSteepResidue N τ u v v' k)) :
      Integrable F ∧
        (∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) =
          Complex.I * (∫ y, F y) / (2 * Real.pi * Complex.I) +
            ∑ k ∈ S, bcfSteepResidue N τ u v v' k := by
    have hd : -δ ≤ δ := by linarith only [hδ]
    have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp hmid
    have hu : Iic (-δ) ∪ Ioc (-δ) δ = Iic δ := Iic_union_Ioc_eq_Iic hd
    have hl : IntegrableOn F (Iic δ) := hu ▸ hneg.union hm
    have hI : Integrable F := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := δ)]
      exact hl.union hpos
    have hsplit : (∫ y, F y) =
        (∫ y in Iic (-δ), F y) + (∫ y in (-δ)..δ, F y) + ∫ y in Ioi δ, F y := by
      calc
        _ = (∫ y in Iic δ, F y) + ∫ y in Ioi δ, F y :=
          by simpa only [compl_Iic] using
            (integral_add_compl (s := Iic δ) measurableSet_Iic hI).symm
        _ = _ := by
          rw [← hu, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hneg hm,
            intervalIntegral.integral_of_le hd]
    refine ⟨hI, ?_⟩
    rw [heq, hsplit]
    apply (div_eq_iff hnorm).2
    rw [add_mul, div_mul_cancel₀ _ hnorm]
    dsimp only [F] at hrectangle ⊢
    linear_combination -hrectangle
  suffices h : Integrable F ∧
      (∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) =
        Complex.I * (∫ y, F y) / (2 * Real.pi * Complex.I) +
          ∑ k ∈ S, bcfSteepResidue N τ u v v' k from ⟨h.1, hdetour, h.2⟩
  by_cases he : 1 / 2 = B
  · have hn : ℓ = 0 := by
      have h : (ℓ : ℝ) < 1 := by linarith only [hlower, he]
      exact Nat.lt_one_iff.mp (by exact_mod_cast h)
    apply finish
    · simpa only [F, ← he, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hleft
    · simp [F, S, hn, ← he]
  -- The adjacent pole inequalities identify exactly the integers in the rectangle.
  have hpoles (k : ℕ) (hk : k ∈ S) : (k : ℝ) ∈ Ioo (1 / 2 : ℝ) B := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨(by norm_num : (1 : ℝ) / 2 < 1).trans_le (by exact_mod_cast hk₁),
      (show (k : ℝ) < B by
        have h : (k : ℝ) ≤ ℓ := by exact_mod_cast hk₂
        linarith only [h, hlower])⟩
  let P := S.map e
  let res (z : ℂ) := -bcfSteepResidue N τ u v v' ⌊z.re⌋₊
  have hcast (k : ℕ) : res (e k) = -bcfSteepResidue N τ u v v' k := by
    change -bcfSteepResidue N τ u v v' ⌊(k : ℂ).re⌋₊ = _
    rw [Complex.natCast_re, Nat.floor_natCast]
  have hinside (z : ℂ) (hz : z ∈ P) :
      z ∈ Ioo (1 / 2 : ℝ) B ×ℂ Ioo (-δ) δ := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hz
    change (k : ℂ) ∈ _
    exact Complex.mem_reProdIm.mpr ⟨by simpa only [Complex.natCast_re] using hpoles k hk,
      by rw [Complex.natCast_im]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
  have hdiff : DifferentiableOn ℂ (bcfUnparametrizedIntegrand N τ u v v')
      ((Icc (1 / 2 : ℝ) B ×ℂ Icc (-δ) δ) \ (P : Set ℂ)) := by
    intro z hz
    obtain ⟨hr, hi⟩ := Complex.mem_reProdIm.mp hz.1
    have hden := hstrip z hr.1 (abs_le.mpr hi)
    have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
      intro h
      obtain ⟨j, rfl⟩ := mellin_sine_zero h
      have hj : (1 : ℤ) ≤ j := by
        have hj₀ : (0 : ℝ) < (j : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (by simpa only [Complex.intCast_re] using hr.1 : (1 : ℝ) / 2 ≤ (j : ℝ))
        have : (0 : ℤ) < j := by exact_mod_cast hj₀
        omega
      have hu : (j : ℝ) < (ℓ : ℝ) + 1 := by
        have hjB : (j : ℝ) ≤ B := by simpa only [Complex.intCast_re] using hr.2
        linarith only [hjB, hupper]
      have hjℓ : j ≤ (ℓ : ℤ) := by
        have : j < (ℓ : ℤ) + 1 := by exact_mod_cast hu
        omega
      have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      apply hz.2
      refine Finset.mem_map.mpr ⟨j.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact_mod_cast (show (1 : ℤ) ≤ (j.toNat : ℤ) by rwa [hjn])
      · exact_mod_cast (show (j.toNat : ℤ) ≤ (ℓ : ℤ) by rwa [hjn])
      · change (j.toNat : ℂ) = (j : ℂ)
        rw [← Int.cast_natCast, hjn]
    rw [show bcfUnparametrizedIntegrand N τ u v v' = _ from
      funext (mellin_as_sine N τ u v v')]
    have hfactor : DifferentiableAt ℂ
        (fun w : ℂ => -(Real.pi : ℂ) / Complex.sin (Real.pi * w)) z := by
      fun_prop (disch := exact hsin)
    exact (hfactor.mul
      (mellin_amplitude_differentiable N τ u v v' hden)).differentiableWithinAt
  have hres (z : ℂ) (hz : z ∈ P) :
      ∃ g : ℂ → ℂ, g z = res z ∧ (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) ∧
        ∀ᶠ w in 𝓝[≠] z, bcfUnparametrizedIntegrand N τ u v v' w = g w / (w - z) := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hz
    rw [hcast]
    exact mellin_local_numerator N τ u v v' k
      (hstrip k (by simpa using (hpoles k hk).1.le) (by simpa using hδ.le))
  obtain ⟨_, _, hmid, _, hrect⟩ := PathLaws.Analysis.integral_boundary_rect_eq_sum_residues
    (lt_of_le_of_ne hB he) (by linarith only [hδ] : -δ < δ) P hinside hdiff hres
  -- The counterclockwise rectangle subtracts the left upward side.
  -- Solving for the detour changes the sign of the residue sum.
  apply finish hmid
  simpa only [P, Finset.sum_map, hcast, Finset.sum_neg_distrib] using hrect

end KPZErgodicity.GridTail
