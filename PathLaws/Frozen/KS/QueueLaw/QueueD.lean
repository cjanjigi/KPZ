module

public import PathLaws.Frozen.KS.QueueLaw.QueueDepartureMemCkpz
public import PathLaws.Frozen.KS.QueueLaw.QueuePairMemX0

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The two-coordinate queue 𝒟 at temperature one (S, `eq:Ddef`, lines 1066–1072). -/
noncomputable def queueD (θ : Ioi (0 : ℝ)) (f : Y0 θ) : X0 θ :=
  ⟨(f.1.1, ⟨d unitTemperature (queueInput f),
    private_decl% (queue_departure_mem_ckpz f)⟩), private_decl% (queuePair_mem_X0 f)⟩

end PathLaws.KS

end
