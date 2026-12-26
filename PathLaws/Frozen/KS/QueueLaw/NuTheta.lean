module

public import PathLaws.Frozen.KS.QueueLaw.QueueBrownianInput
public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import PathLaws.Frozen.KS.QueueLaw.X0ToHeightPair

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The law ν_θ of the two-coordinate Brownian queue on pinned KPZ height pairs
(S, Definition 2.9 and `eq:nuthetadef`, lines 1075–1079 and 383–395). -/
noncomputable def nuTheta (θ : Ioi (0 : ℝ)) : Measure (HeightState × HeightState) :=
  (queueBrownianInput θ).map (X0.toHeightPair ∘ queueD θ)

end PathLaws.KS

end
