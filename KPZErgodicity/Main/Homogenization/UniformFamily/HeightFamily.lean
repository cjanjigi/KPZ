module

public import KPZErgodicity.Main.Provider.Homogenization.StochasticHomogenization

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The coupled height family follows from `homogenization_height_family`, the
existence step for `cor:StHom`. -/
theorem homogenization_global_height_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ H : HomogenizationPotential →
        Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → ℝ → ℝ,
      ∀ (U : HomogenizationPotential) (t ε : Set.Ioi (0 : ℝ)),
        is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
          (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
          (homogenizationInitialHeight U ε) (H U t ε) := by
  -- Choose simultaneously from the height families on the common event.
  filter_upwards [homogenization_height_family P W hW Z hZ] with ω hω
  choose H hH using hω
  exact ⟨H, hH⟩

end KPZErgodicity

end
