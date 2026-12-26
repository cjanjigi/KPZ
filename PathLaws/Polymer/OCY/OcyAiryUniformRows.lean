module

public import PathLaws.Polymer.OCY.OcySteepFredholmIdentity
public import PathLaws.Polymer.OCY.OcySteepVerticalBounds
public import PathLaws.Polymer.OCY.OcySteepOuterBounds
public import PathLaws.Polymer.OCY.OcySteepResidueBounds
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

local notation "twoPiI" => (2 * Real.pi * Complex.I : ℂ)
local notation "sinEighth" => Real.sin (Real.pi / 8)

private theorem sin_eighth_pos : 0 < sinEighth :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem sin_lower_of_between_poles {s : ℂ} (k : ℕ)
    (hlo : 1 / 8 ≤ s.re - k) (hhi : s.re - k ≤ 7 / 8) :
    sinEighth ≤ ‖Complex.sin (Real.pi * s)‖ := by
  let t := Real.pi * (s.re - k)
  have htlo : Real.pi / 8 ≤ t := by
    dsimp [t]
    calc
      _ = Real.pi * (1 / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
  have hthi : t ≤ Real.pi - Real.pi / 8 := by
    dsimp [t]
    calc
      _ ≤ Real.pi * (7 / 8) := mul_le_mul_of_nonneg_left hhi Real.pi_pos.le
      _ = _ := by ring
  have hsmall : -(Real.pi / 2) ≤ Real.pi / 8 := by linarith [Real.pi_pos]
  have hsin : sinEighth ≤ Real.sin t := by
    by_cases ht : t ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hsmall ht htlo
    · rw [← Real.sin_pi_sub t]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hsmall (by linarith) (by linarith)
  let w : ℂ := Real.pi * s
  have hre : w.re = t + (k : ℝ) * Real.pi := by
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, t]
    ring
  have hreal : sinEighth ≤ |Real.sin w.re| := by
    rw [hre, Real.sin_add_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul]
    exact hsin.trans (le_abs_self _)
  have hproj : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    simp only [Complex.sin_eq w, Complex.add_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cosh_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.cos_ofReal_im,
      Complex.sinh_ofReal_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
  calc
    sinEighth ≤ |Real.sin w.re| := hreal
    _ ≤ |(Complex.sin w).re| := by
      rw [hproj, abs_mul, abs_of_nonneg ((Real.one_le_cosh _).trans' zero_le_one)]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh _)
    _ ≤ ‖Complex.sin w‖ := Complex.abs_re_le_norm _

private theorem steep_chart_re_le (θ : Ici (1 : ℝ)) (r : ℝ) :
    (bcfSteepChart θ r).re ≤ θ.1 - 1 / 4 := by
  rw [(bcf_steep_chart_geometry θ).1 r]
  simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact (sub_le_self _ (le_max_right _ _)).trans (min_le_right _ _)

private theorem mellin_weight_factorization (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (v v' z : ℂ) (hz : 0 < z.re) :
    bcfUnparametrizedIntegrand N τ u v v' (z - v) =
      ((-(Real.pi : ℂ) / Complex.sin (Real.pi * (z - v))) / (z - v')) *
        (bcfSteepWeight N τ u θ v * (bcfSteepWeight N τ u θ z)⁻¹) := by
  have hθ : Complex.Gamma θ.1 ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by exact zero_lt_one.trans_le θ.2)
  have hGz := Complex.Gamma_ne_zero_of_re_pos hz
  have hgamma : (Complex.Gamma v / Complex.Gamma θ.1) ^ (N + 1) /
      (Complex.Gamma z / Complex.Gamma θ.1) ^ (N + 1) =
        (Complex.Gamma v / Complex.Gamma z) ^ (N + 1) := by
    rw [← div_pow]
    congr 1
    field_simp
  have hphase :
      (-(τ.1 : ℂ) * (v ^ 2 - (θ.1 : ℂ) ^ 2) / 2 - (Real.log u.1 : ℂ) * (v - θ.1)) -
        (-(τ.1 : ℂ) * (z ^ 2 - (θ.1 : ℂ) ^ 2) / 2 - (Real.log u.1 : ℂ) * (z - θ.1)) =
      (Real.log u.1 : ℂ) * (z - v) + (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2) := by ring
  have hreflect (s : ℂ) :
      Complex.Gamma (-s) * Complex.Gamma (1 + s) =
        -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
    rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg,
      div_neg, neg_div]
  unfold bcfUnparametrizedIntegrand
  rw [hreflect, sub_add_cancel, show v + (z - v) = z by ring]
  have hweight : bcfSteepWeight N τ u θ v * (bcfSteepWeight N τ u θ z)⁻¹ =
      (Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * (z - v) +
          (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2)) := by
    rw [← div_eq_mul_inv, bcfSteepWeight, bcfSteepWeight, mul_div_mul_comm,
      hgamma, ← Complex.exp_sub, hphase]
  rw [hweight]
  simp only [div_eq_mul_inv]
  ring

private theorem steep_vertical_factor_bound (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (σScale : PositiveTime) (r r' y : ℝ) :
    let s := σScale.1
    let v := bcfSteepChart θ (s * r)
    let p := bcfSteepLineIndex θ.1 v.re
    let z : ℂ := (θ.1 + (p : ℝ) / 4 : ℝ) + (s * y : ℝ) * Complex.I
    p ∈ ({1, 2} : Set ℕ) ∧
    ‖bcfSteepVerticalIntegrand N τ u θ σScale r r' y‖ ≤
      (Real.pi / sinEighth * 2 * s * (s * 2) / ‖twoPiI‖ ^ 2) *
        (‖bcfSteepWeight N τ u θ v‖ * ‖(bcfSteepWeight N τ u θ z)⁻¹‖) := by
  intro s v p z
  let v' := bcfSteepChart θ (s * r')
  let k := bcfSteepPoleCount θ.1 v.re
  have hv := steep_chart_re_le θ (s * r)
  obtain ⟨hp, hlo, hhi, _⟩ := bcf_steep_line_selection θ.1 v.re hv
  change p = 1 ∨ p = 2 at hp
  have hp' : p ∈ ({1, 2} : Set ℕ) := by simpa only [mem_insert_iff, mem_singleton_iff] using hp
  refine ⟨hp', ?_⟩
  -- The adjacent pole gaps give a uniform sine bound at every inner height.
  have hzre : z.re = θ.1 + (p : ℝ) / 4 := by simp [z]
  change v.re + (k : ℝ) + 1 / 8 ≤ θ.1 + (p : ℝ) / 4 at hlo
  change θ.1 + (p : ℝ) / 4 + 1 / 8 ≤ v.re + ((k + 1 : ℕ) : ℝ) at hhi
  push_cast at hhi
  have hsin : sinEighth ≤ ‖Complex.sin (Real.pi * (z - v))‖ := by
    apply sin_lower_of_between_poles k <;> rw [Complex.sub_re, hzre] <;> linarith only [hlo, hhi]
  -- Both selected lines lie at least half a unit to the right of the full outer chart.
  have hpmin : (1 : ℝ) / 4 ≤ (p : ℝ) / 4 := by rcases hp with hp | hp <;> norm_num [hp]
  have hz : 0 < z.re := by rw [hzre]; linarith only [hpmin, show 1 ≤ θ.1 from θ.2]
  have hsep : 1 / 2 ≤ ‖z - v'‖ := by
    dsimp only [v']
    rw [(bcf_steep_chart_geometry θ).1 (s * r')]
    exact bcf_vertical_denominator_bound θ _ z (by rw [hzre]; linarith only [hpmin])
  have hspeed := (bcf_steep_chart_geometry θ).2.2 (s * r)
  have hs : 0 < s := σScale.2
  have hden : ‖z - v'‖⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsep
    norm_num at h
    exact h
  have hb := sin_eighth_pos
  have hnum : Real.pi / ‖Complex.sin (Real.pi * (z - v))‖ ≤ Real.pi / sinEighth :=
    div_le_div_of_nonneg_left Real.pi_pos.le hb hsin
  -- Factor the weights and include both real scaling factors and the chart speed.
  change ‖bcfUnparametrizedIntegrand N τ u v v' (z - v) *
    ((s : ℂ) * Complex.I) * ((s : ℂ) * deriv (bcfSteepChart θ) (s * r)) / twoPiI ^ 2‖ ≤ _
  rw [mellin_weight_factorization N τ u θ v v' z hz]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg hs.le]
  rw [div_eq_mul_inv (Real.pi / ‖Complex.sin (Real.pi * (z - v))‖)]
  calc
    _ ≤ ((Real.pi / sinEighth * 2) * (‖bcfSteepWeight N τ u θ v‖ *
        ‖(bcfSteepWeight N τ u θ z)⁻¹‖)) * s * (s * 2) / (‖(2 : ℂ)‖ * Real.pi) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr
    _ = _ := by ring

private theorem measurable_steep_kernel (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (σScale : PositiveTime)
    (h : ∀ r r', Integrable (bcfSteepVerticalIntegrand N τ u θ σScale r r')) :
    Measurable (fun p : ℝ × ℝ => bcfSteepKernel N τ u θ σScale h p.1 p.2) := by
  have hGamma : Measurable Complex.Gamma := by
    apply ContinuousOn.measurable_of_countable_compl (s := (range fun n : ℕ => -(n : ℂ))ᶜ)
    · intro z hz
      exact (Complex.continuousAt_Gamma z fun n e => hz ⟨n, e.symm⟩).continuousWithinAt
    · simpa only [compl_compl] using countable_range (fun n : ℕ => -(n : ℂ))
  have hchart : Measurable (bcfSteepChart θ) := by
    obtain ⟨_, _, _, _, _, hcont, _⟩ := bcf_steep_chart_data θ 0 1 zero_lt_one
    have hc := hcont 1 (right_mem_Icc.mpr zero_le_one)
    have heq : bcfSteepChartHomotopy θ 1 = bcfSteepChart θ := by
      funext r
      simp [bcfSteepChartHomotopy]
    rw [heq] at hc
    exact hc.measurable
  let v (r : ℝ) := bcfSteepChart θ (σScale.1 * r)
  have hv : Measurable v := hchart.comp (by fun_prop)
  have htan : Measurable (fun r : ℝ => deriv (bcfSteepChart θ) (σScale.1 * r)) :=
    (measurable_deriv _).comp (by fun_prop)
  let k (r : ℝ) := bcfSteepPoleCount θ.1 (v r).re
  have hk : Measurable k := Nat.measurable_floor.comp (by
    change Measurable (fun r : ℝ => θ.1 + 3 / 8 - (v r).re)
    fun_prop)
  let p (r : ℝ) := bcfSteepLineIndex θ.1 (v r).re
  have hp : Measurable p := by
    change Measurable (fun r : ℝ => if θ.1 ≤ (v r).re + (k r : ℝ) then 2 else 1)
    have hswitch : Measurable (fun r : ℝ => (v r).re + (k r : ℝ)) := by fun_prop
    exact Measurable.piecewise (measurableSet_le measurable_const hswitch)
      measurable_const measurable_const
  -- The selected vertical integrand is Borel jointly in the two chart variables and height.
  have hvertical :
      Measurable (fun x : (ℝ × ℝ) × ℝ => bcfSteepVerticalIntegrand N τ u θ σScale x.1.1 x.1.2 x.2) := by
    let z (x : (ℝ × ℝ) × ℝ) : ℂ :=
      (θ.1 + (p x.1.1 : ℝ) / 4 : ℝ) + (σScale.1 * x.2 : ℝ) * Complex.I
    have hz : Measurable z := by dsimp only [z]; fun_prop
    unfold bcfSteepVerticalIntegrand
    change Measurable (fun x : (ℝ × ℝ) × ℝ =>
      bcfUnparametrizedIntegrand N τ u (v x.1.1) (v x.1.2) (z x - v x.1.1) *
        ((σScale.1 : ℂ) * Complex.I) *
        ((σScale.1 : ℂ) * deriv (bcfSteepChart θ) (σScale.1 * x.1.1)) / twoPiI ^ 2)
    unfold bcfUnparametrizedIntegrand
    fun_prop
  -- The pole count is measurable into ℕ. Each fixed count gives a finite sum.
  let F (x : (ℝ × ℝ) × ℕ) := ∑ j ∈ Finset.Icc 1 x.2, bcfSteepResidue N τ u (v x.1.1) (v x.1.2) j
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro m
    dsimp only [F]
    apply Finset.measurable_fun_sum
    intro j _
    unfold bcfSteepResidue
    fun_prop
  have hsum : Measurable (fun x : ℝ × ℝ => F (x, k x.1)) :=
    hF.comp (measurable_id.prodMk (hk.comp measurable_fst))
  have hres : Measurable (fun x : ℝ × ℝ => bcfSteepResidueRow N τ u θ σScale x.1 x.2) := by
    change Measurable (fun x : ℝ × ℝ => F (x, k x.1) *
      ((σScale.1 : ℂ) * deriv (bcfSteepChart θ) (σScale.1 * x.1)) / twoPiI)
    exact (hsum.mul (measurable_const.mul (htan.comp measurable_fst))).div_const _
  exact hvertical.stronglyMeasurable.integral_prod_right'.measurable.add hres

section

/-- BCF `PFPropBoundKPZ`. One integrable row envelope controls all sufficiently
large pulled-back steep kernel entries. The entries contain the chart tangents,
and the pulled-back formulation supplies joint measurability. The vertical
integral and signed residue row are assembled using
`bcf_steep_residue_row_bound`, the approved per-shift replacement for the
first-pole comparison in `PFeq2.40`. -/
theorem bcf_steep_kernel_uniform_rows (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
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
  ∃ hN : ∀ N r r', Integrable (bcfSteepVerticalIntegrand N (bcfTime d N)
    (bcfArgument d S N) (θ N) σScale r r'),
  ∃ g : ℝ → ℝ, Integrable g ∧
    (∀ N, Measurable (fun p : ℝ × ℝ => bcfSteepKernel N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale (hN N) p.1 p.2)) ∧
    ∀ᶠ N : ℕ in atTop, ∀ r r', ‖bcfSteepKernel N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale (hN N) r r'‖ ≤ g r := by
  intro σScale
  -- The exact finite-rank deformation supplies the inner integral at every rank.
  have hN (N : ℕ) : ∀ r r', Integrable (bcfSteepVerticalIntegrand N (bcfTime d N)
      (bcfArgument d S N) (θ N) σScale r r') := by
    obtain ⟨h, _⟩ := bcf_ocy_steep_fredholm_identity N (bcfTime d N) (bcfArgument d S N) (θ N) σScale
    exact h
  obtain ⟨Cz, hCz, az, haz, hz⟩ := bcf_steep_vertical_weight_bound d S θ hθ hscale hcritical harg
  -- The central, arc and ray estimates are combined in the outer phase bound.
  obtain ⟨Cw, hCw, aw, haw, hw⟩ := bcf_steep_outer_weight_bound d S θ hθ hscale hcritical harg
  -- The approved per-shift estimate bounds the actual pole displacements in
  -- `PFeq2.40`, including the outer tangent and the complete signed sum.
  obtain ⟨Cp, hCp, ap, hap, hp⟩ := bcf_steep_residue_row_bound d S θ hθ hscale hcritical harg
  let s := σScale.1
  have hs : 0 < s := σScale.2
  let D := Real.pi / sinEighth * 2 * s * (s * 2) / ‖twoPiI‖ ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; have := sin_eighth_pos; positivity
  let a := min (aw * s) ap
  let G (y : ℝ) := Real.exp (-(az * s ^ 2) * y ^ 2)
  have hG : Integrable G := integrable_exp_neg_mul_sq (mul_pos haz (sq_pos_of_pos hs))
  let J := ∫ y, G y
  have hJ : 0 ≤ J := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let g (r : ℝ) := (D * Cw * Cz * J + Cp) * Real.exp (-a * |r|)
  have hg : Integrable g := (PathLaws.Analysis.exp_abs_integrable
    (lt_min (mul_pos haw hs) hap)).const_mul _
  refine ⟨hN, g, hg, fun N => measurable_steep_kernel N _ _ _ _ (hN N), ?_⟩
  filter_upwards [hz, hw, hp] with N hz hw hp
  intro r r'
  let M := D * Cw * Cz * Real.exp (-(aw * s) * |r|)
  -- Apply the two phase bounds in the dilated coordinates, then integrate the Gaussian.
  have hpoint (y : ℝ) :
      ‖bcfSteepVerticalIntegrand N (bcfTime d N) (bcfArgument d S N) (θ N) σScale r r' y‖ ≤
        M * G y := by
    obtain ⟨hline, hfactor⟩ :=
      steep_vertical_factor_bound N (bcfTime d N) (bcfArgument d S N) (θ N) σScale r r' y
    have hinner := hz _ hline (s * y)
    have houter := hw (s * r)
    have hinner' : Cz * Real.exp (-az * (s * y) ^ 2) = Cz * G y := by
      dsimp only [G]
      rw [show -az * (s * y) ^ 2 = -(az * s ^ 2) * y ^ 2 by ring]
    have houter' : Cw * Real.exp (-aw * |s * r|) =
        Cw * Real.exp (-(aw * s) * |r|) := by rw [abs_mul, abs_of_pos hs]; ring_nf
    rw [hinner'] at hinner
    rw [houter'] at houter
    calc
      _ ≤ _ := hfactor
      _ ≤ D * ((Cw * Real.exp (-(aw * s) * |r|)) * (Cz * G y)) := by gcongr
      _ = _ := by dsimp only [M]; ring
  have hint :
      ‖∫ y, bcfSteepVerticalIntegrand N (bcfTime d N) (bcfArgument d S N)
        (θ N) σScale r r' y‖ ≤ M * J := by
    have hi := norm_integral_le_of_norm_le (hG.const_mul M) (Eventually.of_forall hpoint)
    rwa [integral_const_mul] at hi
  have hdecay (c : ℝ) (hc : a ≤ c) :
      Real.exp (-c * |r|) ≤ Real.exp (-a * |r|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (abs_nonneg r))
  -- Weaken both exponential rates to the minimum and add the two components.
  calc
    _ ≤ M * J + Cp * Real.exp (-ap * |r|) :=
      (norm_add_le _ _).trans (add_le_add hint (hp r r'))
    _ = (D * Cw * Cz * J) * Real.exp (-(aw * s) * |r|) + Cp * Real.exp (-ap * |r|) := by
      dsimp only [M]
      ring
    _ ≤ (D * Cw * Cz * J) * Real.exp (-a * |r|) + Cp * Real.exp (-a * |r|) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hdecay _ (min_le_left _ _)) (by positivity))
        (mul_le_mul_of_nonneg_left (hdecay _ (min_le_right _ _)) hCp.le)
    _ = g r := by dsimp only [g]; ring

end

end KPZErgodicity.GridTail
