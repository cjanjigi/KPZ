module

public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open ProbabilityTheory MeasureTheory

/-- Kernel composition commutes with conjugation by a measurable equivalence.
The proof uses `Kernel.comp_apply'` and `MeasureTheory.lintegral_map`. -/
theorem kernel_conjugate_comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (e : E ≃ᵐ F) (K L : Kernel E E) :
    ((L ∘ₖ K).comap e.symm e.symm.measurable).map e =
      ((L.comap e.symm e.symm.measurable).map e) ∘ₖ
        ((K.comap e.symm e.symm.measurable).map e) := by
  ext x s hs
  -- Expand both composition laws on a measurable target set.
  have hs' : MeasurableSet (e ⁻¹' s) := e.measurable hs
  rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply,
    Measure.map_apply e.measurable hs, Kernel.comp_apply' _ _ _ hs',
    Kernel.comp_apply' _ _ _ hs]
  simp only [Kernel.map_apply _ e.measurable, Kernel.comap_apply,
    Measure.map_apply e.measurable hs]
  -- Change variables in the law of the intermediate point.
  have hmeas : Measurable (fun b : F => (L (e.symm b)) (e ⁻¹' s)) :=
    (Kernel.measurable_coe L hs').comp e.symm.measurable
  rw [MeasureTheory.lintegral_map hmeas e.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]

end PathLaws.KS.ProjectedFeller
end
