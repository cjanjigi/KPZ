module

public import PathLaws.Frozen.KS.Spaces.Y0
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inclusion of 𝒴₀(θ) into pinned height pairs (S, `eq:Y0thetadef`, lines 828–831). -/
def Y0.toHeightPair {θ : Ioi (0 : ℝ)} (f : Y0 θ) : HeightState × HeightState :=
  (⟨f.1.1, (mem_pinned_iff_provider _).mp f.2.2.1⟩,
    ⟨f.1.2, (mem_pinned_iff_provider _).mp f.2.2.2⟩)

end PathLaws.KS

end
