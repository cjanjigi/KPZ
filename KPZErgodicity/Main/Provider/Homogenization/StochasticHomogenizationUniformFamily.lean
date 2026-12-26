module

public import KPZErgodicity.Main.Homogenization.UniformFamily.Core

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Joint family-uniform homogenization, from `stochastic_homogenization_uniform_family_core` (cor:StHom). -/
theorem stochastic_homogenization_uniform_family_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      ∃ H : HomogenizationPotential →
          Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ (U : HomogenizationPotential) (t ε : Set.Ioi (0 : ℝ)),
          is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (H U t ε)) ∧
        ∀ A : Set HomogenizationPotential,
          UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)) →
          ∀ T : ℝ, 0 < T → ∀ K : Set ℝ, IsCompact K →
            Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
              ⨆ U : A, ⨆ t : Set.Ioi (0 : ℝ), ⨆ _ : t.1 ≤ T,
                homogenizationCompactError U.1 t (H U.1 t) K ε)
              (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) :=
  stochastic_homogenization_uniform_family_core P W hW Z hZ

end KPZErgodicity

end
