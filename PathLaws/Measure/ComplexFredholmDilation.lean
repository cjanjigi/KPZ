module

public import PathLaws.Measure.ComplexFredholmSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace KPZErgodicity.GridTail

noncomputable section

/-- BCF `eqFredholm` and Astra §2E. Real dilation cancels the row factors
against the product Lebesgue Jacobian in each coefficient. -/
theorem fredholm_det_dilation (K : ℝ → ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : FredholmSeries volume K) :
    ∃ hD : FredholmSeries volume (fun x y => (c : ℂ) * K (c * x) (c * y)),
      fredholmDet volume (fun x y => (c : ℂ) * K (c * x) (c * y)) hD =
        fredholmDet volume K h := by
  classical
  have hdet (m : ℕ) (x : Fin m → ℝ) :
      (Matrix.of fun i j => (c : ℂ) * K (c * x i) (c * x j)).det =
        (c : ℂ) ^ m * (Matrix.of fun i j => K (c * x i) (c * x j)).det := by
    let A : Matrix (Fin m) (Fin m) ℂ := fun i j => K (c * x i) (c * x j)
    change Matrix.det ((c : ℂ) • A) = (c : ℂ) ^ m * Matrix.det A
    rw [Matrix.det_smul]
    simp
  -- Each coefficient acquires one factor of c per matrix row.
  have hint (m : ℕ) :
      (∫ x : Fin m → ℝ,
          (Matrix.of fun i j => (c : ℂ) * K (c * x i) (c * x j)).det
          ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ))) =
        ∫ x : Fin m → ℝ, (Matrix.of fun i j => K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) := by
    let P := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
    let G := fredholmIntegrand K m
    have hP : Measure.IsAddHaarMeasure P := by
      change Measure.IsAddHaarMeasure (volume : Measure (Fin m → ℝ))
      infer_instance
    calc
      _ = ∫ x, (c : ℂ) ^ m * G (c • x) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with x
        simpa [G, fredholmIntegrand, Pi.smul_apply, smul_eq_mul] using hdet m x
      _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg P G c (hR := hc.le)]
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Complex.real_smul,
          Complex.ofReal_inv, Complex.ofReal_pow,
          mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne'))]
        rfl
  -- Dilation preserves integrability on finite-dimensional Lebesgue space.
  have hI (m : ℕ) : Integrable
      (fredholmIntegrand (fun x y => (c : ℂ) * K (c * x) (c * y)) m)
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) := by
    let P := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
    have hP : Measure.IsAddHaarMeasure P := by
      change Measure.IsAddHaarMeasure (volume : Measure (Fin m → ℝ))
      infer_instance
    have hs := (h.integrable m).comp_smul hc.ne'
    have hs' := hs.const_mul ((c : ℂ) ^ m)
    apply hs'.congr
    filter_upwards [] with x
    simpa [fredholmIntegrand, Pi.smul_apply, smul_eq_mul] using (hdet m x).symm
  -- Equality degree by degree transfers summability and the determinant.
  have hD : FredholmSeries volume (fun x y => (c : ℂ) * K (c * x) (c * y)) := by
    refine ⟨hI, ?_⟩
    simpa only [fredholmIntegrand, hint] using h.summable
  refine ⟨hD, ?_⟩
  unfold fredholmDet
  simp only [fredholmIntegrand, hint]

end
end KPZErgodicity.GridTail
