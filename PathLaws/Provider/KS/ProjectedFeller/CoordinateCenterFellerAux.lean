module

public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
import Mathlib.Probability.Kernel.Composition.CompMap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PathLaws.KS.ProjectedFeller

/-- The identity and composition laws of `prop:projected-feller` transfer across a
measurable equivalence of state spaces. -/
theorem timeSlice_semigroup_measurableEquiv {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (e : E ≃ᵐ F) (K : Kernel (ℝ≥0 × E) E)
    (hzero : timeSlice K 0 = Kernel.id)
    (hadd : ∀ s t, timeSlice K (s + t) = timeSlice K t ∘ₖ timeSlice K s) :
    let L := (K.comap (fun p => (p.1, e.symm p.2))
      (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))).map e
    timeSlice L 0 = Kernel.id ∧
      ∀ s t, timeSlice L (s + t) = timeSlice L t ∘ₖ timeSlice L s := by
  intro L
  let push := Kernel.deterministic e e.measurable
  let pull := Kernel.deterministic e.symm e.symm.measurable
  -- On each slice the comap changes the initial state and the map changes the output law.
  have hslice (t : ℝ≥0) :
      timeSlice L t = push ∘ₖ timeSlice K t ∘ₖ pull := by
    rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map]
    ext1 x
    rw [Kernel.comap_apply, Kernel.map_apply _ e.measurable]
    change L (t, x) = (K (t, e.symm x)).map e
    rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply]
  -- At time zero the forward and inverse changes of carrier cancel.
  have hidentity : push ∘ₖ pull = Kernel.id := by
    dsimp [push, pull]
    rw [Kernel.deterministic_comp_deterministic]
    ext1 x
    rw [Kernel.deterministic_apply, Kernel.id_apply, Function.comp_apply, e.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · rw [hslice, hzero, Kernel.comp_id, hidentity]
  -- At the intermediate state the inverse change cancels the forward change.
  have hmiddle : pull ∘ₖ push = Kernel.id := by
    dsimp [push, pull]
    rw [Kernel.deterministic_comp_deterministic]
    ext1 x
    rw [Kernel.deterministic_apply, Kernel.id_apply, Function.comp_apply, e.symm_apply_apply]
  intro s t
  rw [hslice, hadd, hslice s, hslice t]
  calc
    push ∘ₖ (timeSlice K t ∘ₖ timeSlice K s) ∘ₖ pull =
        push ∘ₖ (timeSlice K t ∘ₖ ((pull ∘ₖ push) ∘ₖ (timeSlice K s ∘ₖ pull))) := by
          rw [hmiddle, Kernel.id_comp]
          simp only [Kernel.comp_assoc]
    _ = (push ∘ₖ timeSlice K t ∘ₖ pull) ∘ₖ (push ∘ₖ timeSlice K s ∘ₖ pull) := by
          simp only [Kernel.comp_assoc]

/-- Bounded continuous tests transfer the Feller property in `prop:projected-feller`
across a homeomorphism of state spaces. -/
theorem feller_homeomorph {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₜ F) (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K]
    (h : IsFeller K) :
    @IsFeller F _ _ _ ((K.comap (fun p => (p.1, e.symm p.2))
      (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))).map e)
      (Kernel.IsMarkovKernel.map _ e.measurable) := by
  intro t f
  -- Pull the test back to the original carrier and apply its Feller property.
  obtain ⟨g, hg⟩ := h t (f.compContinuous ⟨e, e.continuous⟩)
  refine ⟨g.compContinuous ⟨e.symm, e.symm.continuous⟩, fun x => ?_⟩
  rw [BoundedContinuousFunction.compContinuous_apply, hg]
  -- The integral against the transported law agrees with the integral of the pullback.
  rw [kernelAction, kernelAction, Kernel.map_apply _ e.measurable, Kernel.comap_apply]
  exact (MeasureTheory.integral_map_equiv e.toMeasurableEquiv f).symm

end PathLaws.KS.ProjectedFeller
end
