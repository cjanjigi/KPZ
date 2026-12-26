module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- A strict increment event inherits a real-valued tail bound from a containing
weak increment event. This converts the bound in Dunlap–Sørensen's `lem:chaining`
to the input of `squareDyadicEdgeEvent_tail` for Dauvergne–Virág Lemma 3.3. -/
theorem real_measure_strict_event_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (r B : ℝ)
    (hB : 0 ≤ B) (h : P {ω | r ≤ f ω} ≤ ENNReal.ofReal B) :
    P.real {ω | r < f ω} ≤ B := by
  have hs : P {ω | r < f ω} ≤ ENNReal.ofReal B :=
    (measure_mono (μ := P) (show {ω | r < f ω} ⊆ {ω | r ≤ f ω} from
      fun ω hω => show r ≤ f ω from le_of_lt (show r < f ω from hω))).trans h
  exact (ENNReal.toReal_mono (by simp) hs).trans_eq (ENNReal.toReal_ofReal hB)

end PathLaws

end
