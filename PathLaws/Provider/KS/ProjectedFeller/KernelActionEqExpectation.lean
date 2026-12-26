module

public import PathLaws.Frozen.KS.ProjectedFeller.KernelAction
public import PathLaws.Frozen.KS.ProjectedFeller.RegularSampleLaw
public import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
public import PathLaws.Frozen.KS.ProjectedFeller.ProcessMeasurable

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- The transition pushforward gives the expectation in Proposition 2.1(ii)
(`prop:projected-feller`). -/
theorem kernelAction_eq_expectation_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (t : ℝ≥0) (F : State g →ᵇ ℝ) (f : State g) :
    let Q : Measure (physicalSamples P Z) := regularSampleLaw P Z W hW hZ
    let X := fun ω : physicalSamples P Z => process D g hD hg P Z t (f.1, ω)
    Integrable (F ∘ X) Q ∧
      @kernelAction _ _ _ _ (kernel D g hD hg P Z W hW hZ hgc)
        (kernel_probability D g hD hg P Z W hW hZ hgc) t F f = ∫ ω, F (X ω) ∂Q := by
  let Q : Measure (physicalSamples P Z) := regularSampleLaw P Z W hW hZ
  let X := fun ω : physicalSamples P Z => process D g hD hg P Z t (f.1, ω)
  -- Fixing time and initial state preserves joint measurability.
  have hX : Measurable X :=
    (process_measurable D g hD hg P Z hZ.1 hgc).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let := kernel_probability D g hD hg P Z W hW hZ hgc
  have hF : Integrable F ((kernel D g hD hg P Z W hW hZ hgc) (t, f)) := F.integrable _
  -- The transition law is the pushforward of the regular sample law.
  have hmap : (kernel D g hD hg P Z W hW hZ hgc) (t, f) = Q.map X := rfl
  -- Transfer integrability and the integral through this pushforward.
  constructor
  · exact (integrable_map_measure F.continuous.aestronglyMeasurable hX.aemeasurable).mp (hmap ▸ hF)
  · change (∫ y, F y ∂(kernel D g hD hg P Z W hW hZ hgc) (t, f)) = _
    rw [hmap, integral_map hX.aemeasurable F.continuous.aestronglyMeasurable]

end PathLaws.KS.ProjectedFeller
end
