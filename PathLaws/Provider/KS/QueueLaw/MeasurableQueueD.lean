module

public import PathLaws.Provider.KS.QueueLaw.MeasurableQueueDAux

@[expose] public section

namespace PathLaws.KS

open Set MeasureTheory

/-- S, `eq:Ddef` and Definition 2.9: the queue map is Borel measurable. -/
theorem measurable_queueD_provider (θ : Ioi (0 : ℝ)) : Measurable (queueD θ) := by
  exact measurable_queueD_aux θ

end PathLaws.KS

end
