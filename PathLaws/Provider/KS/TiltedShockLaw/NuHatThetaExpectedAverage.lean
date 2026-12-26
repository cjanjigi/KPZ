module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaExpectedAverageBorel
public import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Map
public import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
public import PathLaws.Provider.KS.PairAttraction.Instances

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.PairAttractionInstances

/-- The bounded-continuous averaging formula on pinned pairs (S, Lemma 2.14,
`eq:nuhatexpectation`). -/
theorem nuHatTheta_expected_average_provider (θ : Ioi (0 : ℝ))
    (F : BoundedContinuousFunction (HeightState × HeightState) ℝ) :
    let g := fun ζ p => F (X0.toHeightPair (shockCenterAtGap θ p ζ))
    let e := fun ζ => ∫ p, g ζ p ∂nuThetaOnX0 θ
    (∀ ζ : ℝ, Integrable (g ζ) (nuThetaOnX0 θ)) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Integrable F (nuHatTheta θ) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 (∫ p, F p ∂nuHatTheta θ)) := by
  -- Restrict the test to the measurable pinned-pair space.
  let f : X0 θ → ℝ := fun p => F (X0.toHeightPair p)
  have he := (X0_toHeightPair_embedding θ).measurable
  have hf : Measurable f := F.continuous.measurable.comp he
  have hb : Bornology.IsBounded (range f) := F.isBounded_range.subset (by
    rintro _ ⟨p, rfl⟩
    exact ⟨X0.toHeightPair p, rfl⟩)
  have h := nuHatTheta_expected_average_borel θ f hf hb
  -- Transfer integrability and the integral along the law's pushforward.
  have hm := (lawsOnX0_map θ).2
  have hi : Integrable F (nuHatTheta θ) := by
    rw [← hm, integrable_map_measure F.continuous.aestronglyMeasurable he.aemeasurable]
    exact h.2.2.1
  have heq : (∫ p, F p ∂nuHatTheta θ) = ∫ p, f p ∂nuHatThetaOnX0 θ := by
    rw [← hm, integral_map he.aemeasurable F.continuous.aestronglyMeasurable]
  exact ⟨h.1, h.2.1, hi, heq ▸ h.2.2.2⟩

end PathLaws.KS.TiltedShockLawLocal

end
