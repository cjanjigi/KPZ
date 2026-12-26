module

public import PathLaws.Frozen.KS.HalfLineSHE.WalshTermIntegral

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology
open scoped ENNReal

/-- The square difference estimate used with the uniqueness input in
S, `cor:phipmmeasurable`, follows from the two weighted second moments,
and the squared difference is integrable. -/
theorem positiveDifference_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → ℝ) (hU : Measurable U) (hV : Measurable V)
    (hiU : Integrable (fun ω => |U ω| ^ 2) P)
    (hiV : Integrable (fun ω => |V ω| ^ 2) P)
    {cU cV w : ℝ} (hvU : (∫ ω, |U ω| ^ 2 ∂P) ≤ cU * w)
    (hvV : (∫ ω, |V ω| ^ 2 ∂P) ≤ cV * w) :
    Integrable (fun ω => (U ω - V ω) ^ 2) P ∧
      (∫⁻ ω, ‖U ω - V ω‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (2 * (cU + cV) * w) := by
  simp only [sq_abs] at hiU hiV hvU hvV
  have hBound (ω : Ω) : (U ω - V ω) ^ 2 ≤ 2 * (U ω ^ 2 + V ω ^ 2) := by
    nlinarith [sq_nonneg (U ω + V ω)]
  have hInt := (hiU.add hiV).const_mul (2 : ℝ)
  have hDiff : Integrable (fun ω => (U ω - V ω) ^ 2) P :=
    hInt.mono' ((hU.sub hV).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using hBound ω)
  refine ⟨hDiff, ?_⟩
  simp_rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hDiff (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (calc
    _ ≤ ∫ ω, 2 * (U ω ^ 2 + V ω ^ 2) ∂P := integral_mono hDiff hInt hBound
    _ ≤ _ := by rw [integral_const_mul, integral_add hiU hiV]; linarith)

end PathLaws.KS

end
