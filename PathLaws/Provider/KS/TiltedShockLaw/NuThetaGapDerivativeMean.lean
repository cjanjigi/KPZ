module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaGapGamma

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private theorem gamma_mean_rate_one (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x) (gammaMeasure a 1) ∧
      (∫ x : ℝ, x ∂gammaMeasure a 1) = a := by
  have ha' : 0 < a + 1 := by positivity
  have hm (b : ℝ) : Measurable (gammaPDF b 1) := (measurable_gammaPDFReal b 1).ennreal_ofReal
  -- Multiplication by x raises the shape by one, with coefficient a.
  have he : (fun x : ℝ => (gammaPDF a 1 x).toReal • x) =ᵐ[volume]
      fun x => a * gammaPDFReal (a + 1) 1 x := by
    have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hzero] with x hx
    rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one x)]
    rcases lt_or_gt_of_ne hx with hx | hx
    · simp only [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_mul, mul_zero]
    · simp only [gammaPDFReal, ite_eq_left hx.le, Real.one_rpow, one_mul, add_sub_cancel_right]
      have hp : x ^ a = x ^ (a - 1) * x := by
        simpa only [sub_add_cancel] using Real.rpow_add_one hx.ne' (a - 1)
      rw [Real.Gamma_add_one ha.ne', hp]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', ha.ne']
  -- Unit mass and nonnegativity give integrability of the real density.
  have hI : Integrable (gammaPDFReal (a + 1) 1) := by
    simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha' zero_lt_one _)] using
      integrable_toReal_of_lintegral_ne_top (hm (a + 1)).aemeasurable
        ((lintegral_gammaPDF_eq_one ha' zero_lt_one).trans_ne ENNReal.one_ne_top)
  have htop : ∀ᵐ x ∂volume, gammaPDF a 1 x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' (hm a) htop).2 ((hI.const_mul a).congr he.symm)
  · rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (hm a) htop,
      integral_congr_ae he, integral_const_mul, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (gammaPDFReal_nonneg ha' zero_lt_one)) hI.aestronglyMeasurable]
    change a * (∫⁻ x, gammaPDF (a + 1) 1 x).toReal = a
    rw [lintegral_gammaPDF_eq_one ha' zero_lt_one, ENNReal.toReal_one, mul_one]

/-- The gap derivative has mean 2θ by its Gamma law (S, `eq:RNderiv` and `eq:Rdef`). -/
theorem nuTheta_gap_derivative_mean_provider (θ : Ioi (0 : ℝ)) (x : ℝ) :
    let D := fun p : HeightState × HeightState => gapDerivative p.1.1 p.2.1 x
    Integrable D (nuTheta θ) ∧ (∫ p, D p ∂nuTheta θ) = 2 * θ.1 := by
  -- Transfer the first moment along the sealed Gamma law.
  have hlaw := (nuTheta_gap_gamma θ).1 x
  obtain ⟨hi, hm⟩ := gamma_mean_rate_one (2 * θ.1) (mul_pos zero_lt_two θ.2)
  exact ⟨hlaw.integrable hi, hlaw.integral_eq.trans hm⟩

end PathLaws.KS.TiltedShockLawLocal

end
