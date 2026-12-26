module

public import PathLaws.Frozen.KS.Spaces.Pinned

@[expose] public section

namespace PathLaws.KS

/-- Membership in the pinned height slice is vanishing at zero (S, `eq:CKPZ0def`). -/
theorem mem_pinned_iff_provider (f : ↥GreensCDRP.ckpz) : f ∈ pinned ↔ f.1 0 = 0 := by
  change (∃ g : KPZErgodicity.HeightState, g.1 = f) ↔ f.1 0 = 0
  constructor
  · rintro ⟨g, rfl⟩
    exact g.2
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

end PathLaws.KS

end
