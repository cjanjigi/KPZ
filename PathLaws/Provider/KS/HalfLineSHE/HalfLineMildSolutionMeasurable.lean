module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionMeasurableAux3

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory

/-- For Dunlap–Sørensen `cor:phipmmeasurable`, the killed mild solution has
a version measurable for the raw signed-quadrant noise. The original field is
measurable after adjoining the ambient measurable null events. -/
theorem halfLineMildSolution_measurable_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign)
    (U : halfLineDomain σ → Ω → ℝ) (hU : IsHalfLineContinuousMildSolution P W σ θ U) :
    Measurable[halfLineNoiseSigma P W σ] (fun ω p => U p ω) ∧
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ V ∧ HasHalfLineTraces σ θ V ∧
      Measurable[halfLineRawNoiseSigma W σ] (fun ω p => V p ω) ∧
      (∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω) := by
  -- Local Picard limits give raw-noise representatives of the sealed solution.
  obtain ⟨F, hF, hRaw⟩ := exists_halfLineMildSolution_raw_coordinate_versions P W hW θ σ
  -- Reconstruct on a common event from dense coordinates and apply sealed uniqueness.
  exact halfLineMildSolution_measurable_of_raw_coordinate_versions P W hW θ σ U F hU hF hRaw

end PathLaws.KS

end
