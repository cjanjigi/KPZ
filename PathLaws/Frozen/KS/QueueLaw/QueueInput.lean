module

public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Provider.KS.Spaces.MemPinnedIff

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- Regard the KS input of 𝒟 as a guarded KH queue input at temperature one
(S, `eq:Ddef`, lines 1066–1072). -/
def queueInput {θ : Ioi (0 : ℝ)} (f : Y0 θ) : QueueInput unitTemperature := by
  let B : PinnedPath := ⟨⟨f.1.1.1, f.1.1.2.1⟩, (mem_pinned_iff_provider _).mp f.2.2.1⟩
  let Yp : PinnedPath := ⟨⟨f.1.2.1, f.1.2.2.1⟩, (mem_pinned_iff_provider _).mp f.2.2.2⟩
  -- The ordered left slopes are the KH domain condition.
  have hdom := (queue_preserves_left_slopes_provider unitTemperature B Yp
    (-θ.1) θ.1 f.2.1.2.1 f.2.1.2.2.2 (neg_lt_self θ.2)).1
  exact ⟨(B, Yp), hdom, queue_integrals_of_domain_provider unitTemperature B Yp hdom⟩

end PathLaws.KS

end
