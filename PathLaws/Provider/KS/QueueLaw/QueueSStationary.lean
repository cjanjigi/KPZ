module

public import PathLaws.Frozen.KS.QueueLaw.QueueS
public import PathLaws.Frozen.KS.QueueLaw.QueueBrownianInput
public import PathLaws.Frozen.KS.Spaces.SpatialTranslate
public import Mathlib.Probability.IdentDistrib
import PathLaws.Provider.KS.QueueLaw.QueueSStationaryAux
import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- Dunlap–Sørensen, `eq:Sdef`: the workload process is stationary under spatial translations. -/
theorem queueS_stationary_provider (θ : Ioi (0 : ℝ)) (a : ℝ) :
    IdentDistrib (spatialTranslate a ∘ queueS θ) (queueS θ)
      (queueBrownianInput θ) (queueBrownianInput θ) := by
  -- Subtracting each input's value at a reanchors its increments.
  have hpair (f : Y0 θ) :
      (queueInput (centerQueueInput θ a f)).1 =
        (reanchorPinned a (queueInput f).1.1, reanchorPinned a (queueInput f).1.2) := by
    apply Prod.ext <;> apply Subtype.ext <;> apply ContinuousMap.ext <;> intro x <;>
      simp [centerQueueInput, queueInput, spatialCenterPair, spatialCenterHeight,
        spatialCenter, reanchorPinned, PathLaws.reanchorPath, add_comm]
  -- Translate the past integration variable using the guarded workload identity.
  have htranslate : spatialTranslate a ∘ queueS θ = queueS θ ∘ centerQueueInput θ a := by
    funext f x
    simpa [queueS, spatialTranslate, add_comm] using
      (q_reanchor unitTemperature a (queueInput f) (queueInput (centerQueueInput θ a f))
        (hpair f) x).symm
  -- Stationarity of the independent input increments gives equality of workload laws.
  have hpres := centerQueueInput_measurePreserving θ a
  have hS := measurable_queueS θ
  rw [htranslate]
  refine ⟨(hS.comp hpres.measurable).aemeasurable, hS.aemeasurable, ?_⟩
  rw [← Measure.map_map hS hpres.measurable, hpres.map_eq]

end PathLaws.KS

end
