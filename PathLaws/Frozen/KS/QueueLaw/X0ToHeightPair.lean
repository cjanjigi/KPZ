module

public import PathLaws.Frozen.KS.Spaces.X0
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inclusion of 𝒳₀(θ) into pinned height pairs (S, `eq:X0thetadef`, lines 836–839). -/
def X0.toHeightPair {θ : Ioi (0 : ℝ)} (f : X0 θ) : HeightState × HeightState :=
  (⟨f.1.1, (mem_pinned_iff_provider _).mp f.2.2.1⟩,
    ⟨f.1.2, (mem_pinned_iff_provider _).mp f.2.2.2⟩)

end PathLaws.KS

end
