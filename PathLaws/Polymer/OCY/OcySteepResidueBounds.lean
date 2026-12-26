module

public import PathLaws.Polymer.OCY.OcySteepResidueBoundsAux
public import PathLaws.Analysis.ExpIntegrability

@[expose] public section

/-! # Uniform bounds on the signed BCF residue row -/

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY Set Filter
open scoped Topology BigOperators

noncomputable section

local notation "horizontalPhase(" θ ", " y ")" =>
  (fun t : ℝ => Real.log ‖Complex.Gamma ((t : ℂ) + (y : ℂ) * Complex.I)‖ -
    Complex.re (deriv Complex.digamma (θ : ℂ)) / 2 * (t - θ) ^ 2 -
    Complex.re (Complex.digamma (θ : ℂ)) * t)

private theorem selected_residue_geometry (θ : Ici (1 : ℝ)) (y : ℝ)
    (hL : bcfSteepPoleCount θ.1 (bcfSteepContour θ y).re ≠ 0) :
    let z := (bcfSteepContour θ y).re
    let ℓ := bcfSteepPoleCount θ.1 z
    Real.sqrt (θ.1 / 2 - 1 / 16) < |y| ∧
      θ.1 / 2 - 1 / 16 ≤ y ^ 2 ∧ (ℓ : ℝ) ≤ |y| + 3 / 8 ∧
      z + ℓ ≤ θ.1 + 3 / 8 := by
  intro z ℓ
  let x := θ.1
  let h := Real.sqrt (x / 2 - 1 / 16)
  have hx : 1 ≤ x := θ.2
  have hsq : h ^ 2 = x / 2 - 1 / 16 := Real.sq_sqrt (by linarith only [hx])
  have hc : ¬ |y| ≤ h := by
    intro hc
    have hz : z = x - 1 / 4 := by
      simp only [z, bcf_steepContour_re, show Real.sqrt (θ.1 / 2 - 1 / 16) = h from rfl, x,
        ite_eq_left hc]
    apply hL
    change ℓ = 0
    rw [show ℓ = ⌊x + 3 / 8 - z⌋₊ from rfl, Nat.floor_eq_zero, hz]
    linarith
  have hy := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge hc) 2
  rw [hsq, sq_abs] at hy
  have hz : x - |y| ≤ z ∧ z ≤ x := by
    change x - |y| ≤ (bcfSteepContour θ y).re ∧ (bcfSteepContour θ y).re ≤ x
    rw [bcf_steepContour_re, ite_eq_right hc]
    by_cases ha : |y| ≤ x
    · have hrad : 0 ≤ x ^ 2 - y ^ 2 := by
        rw [← sq_abs y]
        nlinarith only [mul_nonneg (show 0 ≤ x + |y| by linarith only [hx, abs_nonneg y])
          (sub_nonneg.mpr ha)]
      rw [ite_eq_left ha]
      have hroot := Real.sq_sqrt hrad
      refine ⟨(sq_le_sq₀ (sub_nonneg.mpr ha) (Real.sqrt_nonneg _)).mp ?_,
        (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith only [hx])).mp ?_⟩
      · nlinarith only [hroot, mul_nonneg (abs_nonneg y) (sub_nonneg.mpr ha), sq_abs y]
      · linarith only [hroot, sq_nonneg y]
    · rw [ite_eq_right ha]
      exact ⟨le_rfl, sub_le_self _ (abs_nonneg _)⟩
  have hfloor : (ℓ : ℝ) ≤ x + 3 / 8 - z :=
    Nat.floor_le (by linarith only [hz.2])
  exact ⟨lt_of_not_ge hc, hy, by linarith only [hfloor, hz.1], by linarith only [hfloor]⟩

private theorem selected_residue_phase_gain (θ : Ici (1 : ℝ)) (y k d m : ℝ)
    (hθ : 4 ≤ θ.1) (hd : 0 < d) (hm : d / 2 * θ.1 ^ 2 ≤ m)
    (hcenter : Real.sqrt (θ.1 / 2 - 1 / 16) < |y|)
    (hy : θ.1 / 2 - 1 / 16 ≤ y ^ 2) (hy₁ : 1 ≤ |y|)
    (hk : 0 ≤ k) (hk' : k ≤ |y| + 3 / 8)
    (hend : (bcfSteepContour θ y).re + k ≤ θ.1 + 3 / 8) :
    let z := (bcfSteepContour θ y).re
    (d / 108) * |y| * k ≤
      m * (horizontalPhase(θ.1, y) (z + k) - horizontalPhase(θ.1, y) z) := by
  intro z
  let x := θ.1
  have hx : 0 < x := by linarith only [hθ]
  have hm₀ : 0 ≤ m := (by positivity : 0 ≤ d / 2 * x ^ 2).trans hm
  by_cases harc : |y| < x
  · -- Apply the accepted arc phase gain through the right endpoint of the shift.
    have hrad : 0 < x ^ 2 - y ^ 2 := by
      rw [← sq_abs y]
      exact sub_pos.mpr (pow_lt_pow_left₀ harc (abs_nonneg _) (by decide))
    have hz : z = Real.sqrt (x ^ 2 - y ^ 2) := by
      rw [show z = (bcfSteepContour θ y).re from rfl, bcf_steepContour_re,
        ite_eq_right hcenter.not_ge, ite_eq_left harc.le]
    have hg := bcf_arc_residue_phase_gain x z (z + k) y hθ hy harc.le
      hz.ge (hz ▸ Real.sqrt_pos.mpr hrad) (by linarith only [hend]) (le_add_of_nonneg_right hk)
    dsimp only at hg
    have hmul := mul_le_mul_of_nonneg_left hg hm₀
    have hs : |y| ≤ y ^ 2 := by
      rw [← sq_abs y]
      nlinarith only [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy₁)]
    calc
      _ ≤ d / 96 * y ^ 2 * k := by
        apply mul_le_mul_of_nonneg_right _ hk
        calc
          d / 108 * |y| ≤ d / 96 * |y| :=
            mul_le_mul_of_nonneg_right (by linarith only [hd]) (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (d / 2 * x ^ 2) * (y ^ 2 / (48 * x ^ 2) * k) := by field_simp; ring
      _ ≤ m * (y ^ 2 / (48 * x ^ 2) * (z + k - z)) := by
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := hmul
  · -- At the junction and on the rays, use the integrated ray estimate.
    have hxy : x ≤ |y| := le_of_not_gt harc
    have hz : z = x - |y| := by
      rw [show z = (bcfSteepContour θ y).re from rfl, bcf_steepContour_re,
        ite_eq_right hcenter.not_ge]
      rcases eq_or_lt_of_le hxy with he | he
      · have hys : y ^ 2 = x ^ 2 := by rw [← sq_abs y, ← he]
        rw [ite_eq_left he.ge, hys, sub_self, Real.sqrt_zero, he, sub_self]
      · rw [ite_eq_right (not_le.mpr he)]
    have hg := bcf_ray_residue_phase_gain x y k hθ hxy hk hk'
    change |y| * k / (18 * x ^ 2) ≤ horizontalPhase(x, y) (x - |y| + k) -
      horizontalPhase(x, y) (x - |y|) at hg
    rw [hz]
    calc
      _ ≤ d / 36 * |y| * k := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hd]) (abs_nonneg _)) hk
      _ = (d / 2 * x ^ 2) * (|y| * k / (18 * x ^ 2)) := by field_simp; ring
      _ ≤ m * (|y| * k / (18 * x ^ 2)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hm₀

private theorem horizontal_gamma_ne_zero (t y : ℝ) (hy : y ≠ 0) :
    Complex.Gamma ((t : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n e
  exact hy (by simpa using congrArg Complex.im e)

private theorem norm_steep_residue (N : ℕ) (τ u : PositiveTime) (x : ℝ) (v v' : ℂ)
    (k : ℕ) (hy : v.im ≠ 0)
    (hc : τ.1 = ((N : ℝ) + 1) * (deriv Complex.digamma x).re) :
    let δ := Real.log u.1 + ((N : ℝ) + 1) *
      (x * (deriv Complex.digamma x).re - (Complex.digamma x).re)
    ‖bcfSteepResidue N τ u v v' k‖ =
      Real.exp (-((N : ℝ) + 1) *
        (horizontalPhase(x, v.im) (v.re + k) - horizontalPhase(x, v.im) v.re) + δ * k) /
        ‖v + (k : ℂ) - v'‖ := by
  intro δ
  have hv : (v.re : ℂ) + (v.im : ℂ) * Complex.I = v := by apply Complex.ext <;> simp
  have hvk : ((v.re + k : ℝ) : ℂ) + (v.im : ℂ) * Complex.I = (k : ℂ) + v := by
    push_cast
    rw [add_comm (v.re : ℂ), add_assoc, hv]
  have hΓ := norm_pos_iff.mpr (hv ▸ horizontal_gamma_ne_zero v.re v.im hy)
  have hΓk := norm_pos_iff.mpr (hvk ▸ horizontal_gamma_ne_zero (v.re + k) v.im hy)
  simp only [bcfSteepResidue, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Complex.norm_exp]
  rw [← Real.exp_log (div_pos hΓ hΓk), ← Real.exp_nat_mul, ← Real.exp_add,
    Real.log_div hΓ.ne' hΓk.ne']
  congr 2
  rw [hc]
  simp only [δ, hv, hvk, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.div_ofNat_re, zero_mul, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one, pow_two]
  ring

section

/-- BCF `PFlemLargeThetaPoles` and `PFPropBoundKPZ`, Case 2(b): the entire
signed residue row has a common exponential envelope, including its outer tangent.
Under the 2026-12-18 replacement-derivations ruling, the proof applies the accepted
arc gain and bounds every actual pole displacement. -/
theorem bcf_steep_residue_row_bound (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop)
    (hscale : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1))
    (hcritical : ∀ᶠ N : ℕ in atTop,
      (bcfTime d N).1 = ((N : ℝ) + 1) * (deriv Complex.digamma (θ N).1).re)
    (harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2) :
  let σScale : PositiveTime := ⟨(bcfAiryScale d).1⁻¹,
    show 0 < (bcfAiryScale d).1⁻¹ from inv_pos.mpr (bcfAiryScale d).2⟩
  ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ r r' : ℝ,
    ‖bcfSteepResidueRow N (bcfTime d N) (bcfArgument d S N) (θ N) σScale r r'‖ ≤
      C * Real.exp (-a * |r|) := by
  intro σScale
  obtain ⟨B, hB, harg⟩ := harg
  let b := |Real.log S.1| + B
  let L := d.1 / 108
  let c := L / 2
  let P := ((Nat.factorial 3 : ℝ) / (c / 2) ^ 3 * Real.exp (c / 2))
  let s := σScale.1
  have hs : 0 < s := σScale.2
  have hd : 0 < d.1 := d.2
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨128 * s * P, by positivity, c * s / 4, by positivity, ?_⟩
  let Y₀ := 1 + b / c
  have hY₀ : 1 ≤ Y₀ := by dsimp [Y₀]; linarith only [div_nonneg hb hc.le]
  have hlarge := hθ.eventually_ge_atTop (4 + 2 * Y₀ ^ 2)
  have hm := hscale.eventually (eventually_ge_nhds (show d.1 / 2 < d.1 by linarith only [hd]))
  filter_upwards [hlarge, hm, hcritical, harg] with N hlarge hm hcrit harg
  intro r r'
  let x := (θ N).1
  let m := (N : ℝ) + 1
  let δ := Real.log (bcfArgument d S N).1 + m *
    (x * (deriv Complex.digamma x).re - (Complex.digamma x).re)
  let v := bcfSteepChart (θ N) (s * r)
  let v' := bcfSteepChart (θ N) (s * r')
  let y := v.im
  let Y := |y|
  let ℓ := bcfSteepPoleCount x v.re
  have hx : 4 ≤ x := by linarith only [hlarge, sq_nonneg Y₀]
  have hx' : 0 < x := by linarith only [hx]
  have hm' : d.1 / 2 * x ^ 2 ≤ m := (le_div_iff₀ (by positivity)).mp hm
  obtain ⟨hchart, _, htangent⟩ := bcf_steep_chart_geometry (θ N)
  have hv : v = bcfSteepContour (θ N) y := hchart _
  have hv' : v' = bcfSteepContour (θ N) v'.im := hchart _
  -- The center has an empty sum. On the remaining pieces, count the selected poles.
  by_cases hℓ : ℓ = 0
  · change ‖(∑ k ∈ Finset.Icc 1 ℓ,
      bcfSteepResidue N (bcfTime d N) (bcfArgument d S N) v v' k) *
      ((s : ℂ) * deriv (bcfSteepChart (θ N)) (s * r)) / (2 * Real.pi * Complex.I)‖ ≤ _
    rw [hℓ, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
    simp only [Finset.sum_empty, zero_mul, zero_div, norm_zero]
    positivity
  have hvr : v.re = (bcfSteepContour (θ N) y).re := congrArg Complex.re hv
  obtain ⟨hcenter, hy, hcount, hendpoint⟩ := selected_residue_geometry (θ N) y
    (by simpa only [← hvr] using hℓ)
  rw [← hvr] at hcount hendpoint
  have hY : Y₀ ≤ Y := by
    apply (sq_le_sq₀ (by linarith only [hY₀]) (abs_nonneg y)).mp
    rw [sq_abs]
    linarith only [hy, hlarge]
  have hy₀ : y ≠ 0 := by
    intro e
    have : Y = 0 := by simp [Y, e]
    linarith only [hY, hY₀, this]
  -- Control the actual argument error before using the horizontal phase gain.
  have hδ : δ ≤ b := by
    have herr : |δ - Real.log S.1| ≤ B / x ^ 2 := harg
    have hB' : B / x ^ 2 ≤ B := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact le_mul_of_one_le_right hB.le (by nlinarith only [hx, sq_nonneg (x - 1)])
    linarith only [le_abs_self (δ - Real.log S.1), le_abs_self (Real.log S.1), herr, hB']
  have hbY : b ≤ c * Y := by
    have hh := mul_le_mul_of_nonneg_left hY hc.le
    dsimp only [Y₀] at hh
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne'] at hh
    linarith only [hh, hc]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 ℓ) :
      ‖bcfSteepResidue N (bcfTime d N) (bcfArgument d S N) v v' k‖ ≤
        (32 * x) * Real.exp (-c * Y) := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    have hkR' : (k : ℝ) ≤ ℓ := by exact_mod_cast hk₂
    have hg := selected_residue_phase_gain (θ N) y k d.1 m hx hd hm' hcenter hy
      (hY₀.trans hY) (by positivity) (hkR'.trans hcount)
      (by rw [← hvr]; linarith only [hkR', hendpoint])
    simp only [← hvr] at hg
    have hnum : -m * (horizontalPhase(x, y) (v.re + k) - horizontalPhase(x, y) v.re) +
        δ * k ≤ -c * Y := by
      have hgain : L * Y * (k : ℝ) ≤
          m * (horizontalPhase(x, y) (v.re + k) - horizontalPhase(x, y) v.re) := hg
      have hcorr := mul_le_mul_of_nonneg_right (hδ.trans hbY) (Nat.cast_nonneg (α := ℝ) k)
      have hdec := mul_le_mul_of_nonneg_left hkR (show 0 ≤ c * Y by positivity)
      dsimp only [c] at hcorr hdec ⊢
      nlinarith only [hgain, hcorr, hdec]
    have hden : 1 / (32 * x) ≤ ‖v + (k : ℂ) - v'‖ := by
      rw [show v + (k : ℂ) - v' =
        bcfSteepContour (θ N) y + (k : ℂ) - bcfSteepContour (θ N) v'.im
        from congrArg₂ (fun a b : ℂ => a + (k : ℂ) - b) hv hv']
      exact bcf_residue_denominator_bound (θ N) y v'.im k hk₁
    rw [norm_steep_residue N _ _ x v v' k hy₀ hcrit]
    change Real.exp _ / ‖v + (k : ℂ) - v'‖ ≤ _
    calc
      _ ≤ Real.exp (-c * Y) / ‖v + (k : ℂ) - v'‖ :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hnum) (norm_nonneg _)
      _ ≤ Real.exp (-c * Y) / (1 / (32 * x)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden
      _ = _ := by rw [one_div, div_inv_eq_mul, mul_comm]
  -- Sum the norms, then absorb the count and inverse denominator into the exponential.
  have hsum : ‖∑ k ∈ Finset.Icc 1 ℓ,
      bcfSteepResidue N (bcfTime d N) (bcfArgument d S N) v v' k‖ ≤
        (64 * (1 + Y) ^ 3) * Real.exp (-c * Y) := by
    have hpoly : (ℓ : ℝ) * (32 * x) ≤ 64 * (1 + Y) ^ 3 := by
      have hxY : x ≤ 2 * (1 + Y) ^ 2 := by
        have hy' : x / 2 - 1 / 16 ≤ Y ^ 2 := by simpa only [Y, sq_abs] using hy
        nlinarith only [hy', abs_nonneg y]
      calc
        _ ≤ (1 + Y) * (32 * (2 * (1 + Y) ^ 2)) := by
          gcongr
          exact hcount.trans (by dsimp only [Y]; linarith)
        _ = _ := by ring
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 ℓ,
          ‖bcfSteepResidue N (bcfTime d N) (bcfArgument d S N) v v' k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 ℓ, (32 * x) * Real.exp (-c * Y) := Finset.sum_le_sum hterm
      _ = ((ℓ : ℝ) * (32 * x)) * Real.exp (-c * Y) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  have habsorb := PathLaws.Analysis.pow_le_exponential 3
    (show 0 < c / 2 by positivity) (abs_nonneg y)
  have hchartY : s * |r| ≤ 2 * Y := by
    simpa only [abs_mul, abs_of_nonneg hs.le] using
      bcf_steep_chart_abs_le_twice_height (θ N) (s * r)
  have hexponent : -(c / 2) * Y ≤ -(c * s / 4) * |r| := by
    nlinarith only [mul_le_mul_of_nonneg_left hchartY hc.le]
  -- The chart derivative is uniformly bounded, including at the junctions.
  have htan : ‖(s : ℂ) * deriv (bcfSteepChart (θ N)) (s * r)‖ ≤ 2 * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.le, mul_comm 2 s]
    exact mul_le_mul_of_nonneg_left (htangent _) hs.le
  have hnormal : 1 ≤ ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    linarith only [Real.pi_gt_three]
  change ‖(∑ k ∈ Finset.Icc 1 ℓ, _) *
      ((s : ℂ) * deriv (bcfSteepChart (θ N)) (s * r)) / (2 * Real.pi * Complex.I)‖ ≤ _
  rw [norm_div, norm_mul]
  calc
    _ ≤ _ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hnormal
    _ = _ := div_one _
    _ ≤ (64 * (1 + Y) ^ 3 * Real.exp (-c * Y)) * (2 * s) :=
      mul_le_mul hsum htan (norm_nonneg _) (by positivity)
    _ ≤ (64 * (P * Real.exp (c / 2 * Y)) * Real.exp (-c * Y)) * (2 * s) := by
      gcongr
    _ = (128 * s * P) * Real.exp (-(c / 2) * Y) := by
      rw [show -(c / 2) * Y = c / 2 * Y + (-c * Y) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)

end
end
end KPZErgodicity.GridTail
