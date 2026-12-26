module

public import PathLaws.Frozen.KS.QueueLaw.QueueD

@[expose] public section

namespace PathLaws.KS

open Set

/-- The queue output belongs to the pinned space in S, `eq:Ddef`; this is the
membership certified by the definition `queueD`. -/
theorem queueD_mem_X0_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    (queueD θ f).1 ∈ X0 θ := by
  exact (queueD θ f).2

end PathLaws.KS

end
