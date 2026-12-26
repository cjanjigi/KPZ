module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Provider.KS.Spaces.SpatialCenterY0
public import PathLaws.Queues.Scaling

@[expose] public section

namespace PathLaws.KS

open Set PathLaws.Queues

/-- S, Lemma 2.13: the queue commutes with spatial centering. -/
theorem queueD_spatialCenter_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    spatialCenterPair x (queueD θ f).1 =
      (queueD θ ⟨spatialCenterPair x f.1, spatialCenter_Y0_provider θ x f.1 f.2.1⟩).1 := by
  let p := queueInput f
  let p' := queueInput ⟨spatialCenterPair x f.1, spatialCenter_Y0_provider θ x f.1 f.2.1⟩
  -- The centered KS inputs are the reanchored pinned paths.
  have hp : p'.1 = (reanchorPinned x p.1.1, reanchorPinned x p.1.2) := by
    apply Prod.ext <;> apply Subtype.ext <;> apply ContinuousMap.ext <;> intro y <;>
      simp [p, p', queueInput, spatialCenterPair, spatialCenterHeight, spatialCenter,
        reanchorPinned, PathLaws.reanchorPath, add_comm]
  -- Translation of the past integrals cancels the queue normalization.
  have hq (y : ℝ) := q_reanchor unitTemperature x p p' hp y
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext y
    change d unitTemperature p (x + y) - d unitTemperature p x = d unitTemperature p' y
    have hy := hq y
    have h0 := hq 0
    have hpY := congrArg Prod.snd hp
    have heval := congrArg (fun z : PinnedPath => z y) hpY
    simp only [reanchorPinned, PathLaws.reanchorPath, ContinuousMap.coe_mk] at heval
    simp only [zero_add] at h0
    simp only [d]
    rw [heval, hy, h0]
    rw [add_comm y x]
    ring

end PathLaws.KS
end
