module

public import GreensCDRP.Computations.Provider.BridgeSquareIntegral
public import GreensCDRP.Computations.Provider.HeatSquareIntegral

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- The squared heat bridge is integrable for every real time, and its integral is
`lem:int2` (arXiv:2208.11255v3, lines 2291–2296), using
`Provider.integral_bridge_sq` and `Provider.integral_heat_sq_mul_heat_sq_div_heat_sq`. -/
theorem integral_heat_square_all_real (t : ℝ) (ht : 0 < t) (x r : ℝ) :
    Integrable (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) ∧
    (∫ z : ℝ, heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) =
      Real.sqrt t / (2 * Real.sqrt (Real.pi * (t - r) * r)) *
        Set.indicator (Set.Ioo 0 t) (fun _ => 1) r := by
  -- The bridge provider gives integrability on the open time interval.
  have hintegrable : Integrable
      (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) := by
    by_cases hr : r ∈ Set.Ioo 0 t
    · exact (Provider.integral_bridge_sq t ht x).1 r hr
    -- Outside it, at least one heat kernel has nonpositive time.
    · have hz : (fun z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2) = 0 := by
        funext z
        by_cases h : 0 < r
        · have htr : ¬ 0 < t - r := by
            simp only [Set.mem_Ioo, not_and] at hr
            linarith [hr h]
          simp [heat, Set.indicator_of_notMem, htr]
        · simp [heat, Set.indicator_of_notMem, h]
      rw [hz]
      exact integrable_zero _ _ _
  -- The accepted heat-square provider supplies the identity at every real time.
  exact ⟨hintegrable, Provider.integral_heat_sq_mul_heat_sq_div_heat_sq t ht x r⟩

end GreensCDRP
end
