module

public import PathLaws.Measure.ComplexFredholmDilation
public import PathLaws.Polymer.OCY.OcyOuterEndpointLimit
public import PathLaws.Polymer.OCY.OcySteepFredholmIdentityAux

@[expose] public section

open MeasureTheory Set

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

local notation "κ" => (2 * Real.pi * Complex.I : ℂ)

private theorem steep_integrand_dilation (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (σScale : PositiveTime) (δ : ℝ) (hδ : 0 < δ)
    (hstrip : ∀ (r r' : ℝ) (s : ℂ), 1 / 2 ≤ s.re → |s.im| ≤ δ →
      bcfSteepChart θ r + s - bcfSteepChart θ r' ≠ 0) (r r' : ℝ) :
    Integrable (bcfSteepVerticalIntegrand N τ u θ σScale r r') ∧
      Integrable (bcfHomotopyIntegrand N τ u θ δ
        (bcfSteepChart θ (σScale.1 * r)) (bcfSteepChart θ (σScale.1 * r'))) ∧
      (∫ y, bcfSteepVerticalIntegrand N τ u θ σScale r r' y) +
          bcfSteepResidueRow N τ u θ σScale r r' =
        (σScale.1 : ℂ) * ((∫ t, bcfHomotopyIntegrand N τ u θ δ
          (bcfSteepChart θ (σScale.1 * r)) (bcfSteepChart θ (σScale.1 * r')) t) *
          deriv (bcfSteepChart θ) (σScale.1 * r) / κ) := by
  let x := σScale.1 * r
  let x' := σScale.1 * r'
  let v := bcfSteepChart θ x
  let v' := bcfSteepChart θ x'
  let p := bcfSteepLineIndex θ.1 v.re
  let B := θ.1 + (p : ℝ) / 4 - v.re
  let F (y : ℝ) := bcfUnparametrizedIntegrand N τ u v v' ((B : ℂ) + y * Complex.I)
  let T := deriv (bcfSteepChart θ) x
  obtain ⟨hF, hHomotopy, hdetour⟩ :=
    bcf_steep_detour_eq_vertical_add_residues N τ u θ δ hδ x x' (hstrip x x')
  change Integrable F at hF
  -- Changing from z to s = z - v translates the imaginary parameter.
  let G (y : ℝ) := F (y - v.im)
  have hG : Integrable G :=
    (measurePreserving_add_right volume (-v.im)).integrable_comp_of_integrable hF
  have htranslate : (∫ y, G y) = ∫ y, F y := by
    simpa only [G, sub_eq_add_neg] using integral_add_right_eq_self F (-v.im)
  have hparam (y : ℝ) :
      (θ.1 + (p : ℝ) / 4 : ℝ) + (σScale.1 * y : ℝ) * Complex.I - v =
        (B : ℂ) + ((σScale.1 * y - v.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [B, Complex.mul_re, Complex.mul_im]
  have hintegrand (y : ℝ) :
      bcfSteepVerticalIntegrand N τ u θ σScale r r' y =
        (((σScale.1 : ℂ) * Complex.I * ((σScale.1 : ℂ) * T)) / κ ^ 2) *
          G (σScale.1 * y) := by
    unfold bcfSteepVerticalIntegrand
    dsimp only
    rw [show bcfSteepLineIndex θ.1 (bcfSteepChart θ (σScale.1 * r)).re = p from rfl, hparam]
    simp only [G, F, T, x, v, v']
    ring
  -- Positive real dilation cancels the inner tangent factor.
  rw [show bcfSteepVerticalIntegrand N τ u θ σScale r r' = _ from funext hintegrand]
  refine ⟨(hG.comp_mul_left' σScale.2.ne').const_mul _, hHomotopy, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr σScale.2),
    Complex.real_smul, Complex.ofReal_inv, htranslate]
  change _ + bcfSteepResidueRow N τ u θ σScale r r' =
    (σScale.1 : ℂ) * ((∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) * T / κ)
  change (∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) =
    Complex.I * (∫ y, F y) / κ +
      ∑ k ∈ Finset.Icc 1 (bcfSteepPoleCount θ.1 v.re), bcfSteepResidue N τ u v v' k at hdetour
  rw [hdetour]
  change _ + (∑ k ∈ Finset.Icc 1 (bcfSteepPoleCount θ.1 v.re), bcfSteepResidue N τ u v v' k) *
      ((σScale.1 : ℂ) * T) / κ = _
  have hσ : (σScale.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr σScale.2.ne'
  have hκ : κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [hσ, hκ]

section

/-- BCF `eq6.3`. Outer deformation, the signed residues of `eq5.11`,
and real dilation identify both absolutely convergent Fredholm series. -/
theorem bcf_ocy_steep_fredholm_identity (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (σScale : PositiveTime) :
    ∃ h : ∀ r r', Integrable (bcfSteepVerticalIntegrand N τ u θ σScale r r'),
      ∃ hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'),
      ∃ hF : FredholmSeries volume (bcfSteepKernel N τ u θ σScale h),
      ∃ hFC : FredholmSeries volume (bcfOcyKernel N τ u hC),
        fredholmDet volume (bcfSteepKernel N τ u θ σScale h) hF =
          fredholmDet volume (bcfOcyKernel N τ u hC) hFC := by
  -- Astra §6 gives equality after outer deformation at each degree.
  obtain ⟨δ, hδ, hstrip, hinner, hC, hcoeff⟩ :=
    bcf_fredholm_coefficients_homotopy_with_gap N τ u θ
  let U := range (bcfSteepChart θ)
  let H := bcfHomotopyKernel N τ u θ δ U (by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
    exact hinner r r')
  let K := contourFredholmKernel H (bcfSteepChart θ)
  have hFC : FredholmSeries volume (bcfOcyKernel N τ u hC) := bcf_ocy_fredholm_series N τ u
  -- Transfer the absolute convergence of the original series by those equalities.
  have hcoeffeq (m : ℕ) :
      (∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ : Fin m => volume)) =
        ∫ x, fredholmIntegrand (bcfOcyKernel N τ u hC) m x
          ∂(Measure.pi fun _ : Fin m => volume) := (hcoeff m).2.2
  have hK : FredholmSeries volume K := by
    refine ⟨fun m => (hcoeff m).1, ?_⟩
    simpa only [hcoeffeq] using hFC.summable
  have hdet : fredholmDet volume K hK = fredholmDet volume (bcfOcyKernel N τ u hC) hFC := by
    simp only [fredholmDet, hcoeffeq]
  -- Identify the steep entries after inner deformation and the change of variables.
  have h (r r' : ℝ) : Integrable (bcfSteepVerticalIntegrand N τ u θ σScale r r') :=
    (steep_integrand_dilation N τ u θ σScale δ hδ.1 hstrip r r').1
  have hentry : bcfSteepKernel N τ u θ σScale h =
      (fun r r' => (σScale.1 : ℂ) * K (σScale.1 * r) (σScale.1 * r')) := by
    funext r r'
    exact (steep_integrand_dilation N τ u θ σScale δ hδ.1 hstrip r r').2.2
  -- Apply the outer real dilation to the whole Fredholm series.
  obtain ⟨hD, hdilate⟩ := fredholm_det_dilation K σScale.1 σScale.2 hK
  have hF : FredholmSeries volume (bcfSteepKernel N τ u θ σScale h) := hentry ▸ hD
  refine ⟨h, hC, hF, hFC, ?_⟩
  simpa only [fredholmDet, hentry] using hdilate.trans hdet

end

end KPZErgodicity.GridTail
