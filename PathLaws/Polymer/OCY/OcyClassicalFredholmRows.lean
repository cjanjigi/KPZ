module

public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.Polymer.OCY.OcyClassicalDetourRows
public import PathLaws.Polymer.OCY.OcyClassicalVerticalRows
public import PathLaws.Polymer.OCY.TodaWhittaker

@[expose] public section

/-! # Row bounds for the classical OCY Fredholm series -/

open MeasureTheory Set PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

section

/-- BCF `eqnest`, `kuineq1`, and `exponentialdecaycutoff`. The vertical rays
and finite detour together give an integrable row bound for the classical kernel. -/
theorem bcf_ocy_kernel_row_bound (N : ℕ) (τ u : PositiveTime)
    (h : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r')) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ r r', ‖bcfOcyKernel N τ u h r r'‖ ≤ g r := by
  -- Use the vertical Gaussian estimate and the finite-detour exponential estimate.
  obtain ⟨D, hD, hvertical⟩ := bcf_vertical_row_envelope N τ u
  obtain ⟨c, hc, M, -, hdetour⟩ := bcf_detour_row_envelope N τ u
  let verticalRow (r : ℝ) := D * Real.exp (-(τ.1 / 16) * r ^ 2)
  let gaussian (t : ℝ) := Real.exp (-(τ.1 / 8) * t ^ 2)
  let detourRow (r : ℝ) := M * Real.exp (-c * |r|)
  have hgaussian : Integrable gaussian := integrable_exp_neg_mul_sq (div_pos τ.2 (by norm_num))
  have hverticalRow : Integrable verticalRow :=
    (integrable_exp_neg_mul_sq (div_pos τ.2 (by norm_num))).const_mul D
  have hdetourRow : Integrable detourRow := (integrable_exp_neg_mul_abs c hc).const_mul M
  -- The two integrated envelopes give one integrable witness for every column.
  refine ⟨fun r => (∫ t, gaussian t) * verticalRow r + 3 * detourRow r,
    (hverticalRow.const_mul _).add (hdetourRow.const_mul _), fun r r' => ?_⟩
  let f := bcfOcyIntegrand N τ u r r'
  let vertical : Set ℝ := Iio 0 ∪ Ici 3
  let detour : Set ℝ := Ico 0 3
  have hverticalSet : MeasurableSet vertical := measurableSet_Iio.union measurableSet_Ici
  have hdetourSet : MeasurableSet detour := measurableSet_Ico
  have hcompl : verticalᶜ = detour := by
    ext t
    simp only [vertical, detour, mem_compl_iff, mem_union, mem_Iio, mem_Ici, mem_Ico,
      not_or, not_lt, not_le]
  -- On the vertical rays, factor out the row Gaussian and bound the inner mass
  -- by the Gaussian integral over the whole real line.
  have hverticalIntegral : ‖∫ t in vertical, f t‖ ≤ (∫ t, gaussian t) * verticalRow r := by
    have hmajorant := hgaussian.const_mul (verticalRow r)
    have hnonneg : 0 ≤ᵐ[volume] fun t => verticalRow r * gaussian t :=
      ae_of_all _ (fun _ => by dsimp only [verticalRow, gaussian]; positivity)
    calc
      _ ≤ ∫ t in vertical, verticalRow r * gaussian t := by
        apply norm_integral_le_of_norm_le hmajorant.integrableOn
        filter_upwards [ae_restrict_mem hverticalSet] with t ht
        exact hvertical r r' t ht
      _ ≤ ∫ t, verticalRow r * gaussian t := setIntegral_le_integral hmajorant hnonneg
      _ = _ := by rw [integral_const_mul, mul_comm]
  -- The finite detour occupies three units of parameter length.
  have hdetourIntegral : ‖∫ t in detour, f t‖ ≤ 3 * detourRow r := by
    have hmajorant : IntegrableOn (fun _ : ℝ => detourRow r) detour :=
      integrableOn_const (show volume (Ico (0 : ℝ) 3) ≠ ⊤ from measure_Ico_lt_top.ne)
    calc
      _ ≤ ∫ _ in detour, detourRow r := by
        apply norm_integral_le_of_norm_le hmajorant
        filter_upwards [ae_restrict_mem hdetourSet] with t ht
        exact hdetour r r' t ht
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        dsimp only [detour]
        rw [Real.volume_real_Ico_of_le (by norm_num), sub_zero]
  -- Split the kernel integral over the complementary contour pieces.
  change ‖∫ t, f t‖ ≤ _
  rw [← integral_add_compl hverticalSet (h r r'), hcompl]
  exact (norm_add_le _ _).trans (add_le_add hverticalIntegral hdetourIntegral)

/-- BCF `exponentialdecaycutoff` and `eq7.2`. The original classical kernel
has an absolutely convergent Fredholm series by the Hadamard row estimate. -/
theorem bcf_ocy_fredholm_series (N : ℕ) (τ u : PositiveTime) :
    FredholmSeries volume (bcfOcyKernel N τ u (bcf_ocy_integrand_integrable N τ u)) := by
  let h := bcf_ocy_integrand_integrable N τ u
  -- The integrable witness controls each row of the coefficient matrices.
  obtain ⟨g, hg, hbound⟩ := bcf_ocy_kernel_row_bound N τ u h
  -- Joint measurability and the Hadamard bound give absolute convergence.
  have hmeasurable := bcf_ocy_kernel_measurable N τ u h
  exact fredholm_series_of_row_bound volume _ hmeasurable g hg hbound

end

end KPZErgodicity.GridTail
