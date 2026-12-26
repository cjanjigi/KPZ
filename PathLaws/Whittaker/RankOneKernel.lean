module

public import PathLaws.Whittaker.Defs
public import PathLaws.Polymer.OCY.TodaWhittaker

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal

namespace PathLaws.Whittaker

noncomputable section

/-- The rank-one kernel from Kozlowski's `definition fct Whittaker par Mellin-Barnes`,
as checked by `whittakerFourier_rank_one` in the OCY rank-one probe. -/
theorem givental_rank_one (x a : TodaState 0) :
    giventalIntegral 0 x a = Complex.exp (Complex.I * ((a 0 * x 0 : ℝ) : ℂ)) := by
  -- The empty product of coordinate measures is a probability measure.
  let : ∀ i : (Σ k : Fin 0, Fin (k.val + 1)), IsProbabilityMeasure (volume : Measure ℝ) :=
    fun i => i.1.elim0
  let : IsProbabilityMeasure (volume : Measure (TriangleCoordinates 0)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ => (volume : Measure ℝ)))
  -- The sole row increment is x, and there are no energy terms.
  have heq (z : TriangleCoordinates 0) :
      whittakerFourierIntegrand 0 x a z = Complex.exp (Complex.I * ((a 0 * x 0 : ℝ) : ℂ)) := by
    have hphase : (∑ k : Fin 1, a k * whittakerRowIncrement 0 x z k) = a 0 * x 0 := by
      rw [Fin.sum_univ_one]
      congr 1
      unfold whittakerRowIncrement
      change (∑ i : Fin 1, triangleEntry 0 x z 0 i) - (∑ i : Fin 0, Fin.elim0 i : ℝ) = x 0
      simp only [Fin.sum_univ_one, Finset.sum_of_isEmpty, sub_zero]
      rfl
    simp only [whittakerFourierIntegrand, hphase, whittakerEnergy, Finset.sum_of_isEmpty,
      Complex.ofReal_zero, sub_zero]
  -- Integrating that constant over the empty product gives the initial condition.
  unfold giventalIntegral
  simp only [heq, integral_const, probReal_univ, one_smul]

end
end PathLaws.Whittaker
