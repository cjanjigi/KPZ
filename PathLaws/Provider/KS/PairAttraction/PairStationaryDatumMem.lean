module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import PathLaws.Frozen.KS.Spaces.Y
import PathLaws.Provider.KS.PairAttraction.HeightStationaryDatumMem

@[expose] public section

namespace PathLaws.KS

open Filter KPZErgodicity KPZErgodicity.AppendixC Set
open scoped Topology

/-- The two initial heights in 𝒴(θ) supply stationary density data in the JRS
`specialW` classes at −θ and θ, as used in S, Proposition 2.11
(`prop:spatially-homog-convergence`). -/
theorem pair_stationary_datum_mem_provider (θ : Ioi (0 : ℝ)) (p : HeightProfile × HeightProfile)
    (hp : p ∈ Y θ) : p ∈ pairAttractionBasin θ := by
  -- Apply the stationary-data check separately to the two slopes of 𝒴(θ).
  obtain ⟨hminusTop, hminusBot, hplusTop, hplusBot⟩ := hp
  have hminus := height_stationary_datum_mem p.1 _ (neg_lt_zero.mpr θ.2).ne hminusTop hminusBot
  have hplus := height_stationary_datum_mem p.2 _ θ.2.ne' hplusTop hplusBot
  exact ⟨hminus, hplus⟩

end PathLaws.KS

end
