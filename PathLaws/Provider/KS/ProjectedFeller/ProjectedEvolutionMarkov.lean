module

public import PathLaws.Provider.KS.ProjectedFeller.ProjectedEvolutionMarkovAux

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

/-- An independent start and shared Green sample give the projected Markov process of
Proposition 2.1(i), `prop:projected-feller`, with KS-E7 and KS-E9.
The time-cut calculation is `projectedEvolution_restricted_transition`. -/
theorem projectedEvolution_markov_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (μ : ProbabilityMeasure (HeightTuple N)) :
    let M := (μ : Measure (HeightTuple N)).prod (regularSampleLaw P Z W hW hZ : Measure _)
    (∀ p, process D g hD hg P Z 0 p = projectState D g hD hg p.1) ∧
      IsProjectedMarkovProcess D g hD hg P Z M (kernel D g hD hg P Z W hW hZ hgc) := by
  refine ⟨?_, inferInstance, kernel_probability D g hD hg P Z W hW hZ hgc, ?_, ?_⟩
  · -- The zero-time evolution returns each initial profile before projection.
    intro p
    change projectState D g hD hg (evolve p.2 ⟨(0, 0), le_rfl⟩ p.1) = _
    have h : evolve p.2 ⟨(0, 0), le_rfl⟩ p.1 = p.1 := by
      funext i
      exact physicalEvolution_self _ _ _ _
    rw [h]
  · intro t
    exact (process_measurable D g hD hg P Z hZ.1 hgc).comp (measurable_const.prodMk measurable_id)
  · exact projectedEvolution_restricted_transition D g hD hg P Z W hW hZ hgc μ

end PathLaws.KS.ProjectedFeller
