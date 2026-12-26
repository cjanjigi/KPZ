module

public import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.OccupationLaw
public import PathLaws.Frozen.KS.ProjectedFeller.OneTimeLaw
public import PathLaws.Provider.KS.ProjectedFeller.KernelProbability
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolutionMarkov
import PathLaws.Frozen.KS.ProjectedFeller.ProcessMeasurable

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped NNReal PathLaws.KS.SpaceInstances

private theorem map_prod_eq_bind_of_timeSlice
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (τ : Measure ℝ≥0) (M : Measure X) [SFinite M] (ν₀ : Measure E) [SFinite ν₀]
    (F : ℝ≥0 × X → E) (hF : Measurable F) (K : Kernel (ℝ≥0 × E) E)
    (htransition : ∀ t, Measure.map (fun x => F (t, x)) M = ν₀.bind (timeSlice K t)) :
    Measure.map F (τ.prod M) = (τ.prod ν₀).bind K := by
  refine Measure.ext fun A hA => ?_
  -- Slice the event at each observation time.
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA)]
  have hslice (t : ℝ≥0) :
      M (Prod.mk t ⁻¹' (F ⁻¹' A)) = (ν₀.bind (timeSlice K t)) A := by
    have hm : Measurable (fun x => F (t, x)) := hF.comp measurable_prodMk_left
    rw [← htransition t, Measure.map_apply hm hA]
    rfl
  -- Tonelli writes the occupation measure as the integral of the time-slice laws.
  rw [Measure.bind_apply hA K.measurable.aemeasurable,
    lintegral_prod _ (K.measurable_coe hA).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [hslice t, Measure.bind_apply hA (timeSlice K t).measurable.aemeasurable]
  rfl

/-- The independent uniform observation has the occupation law in the proof of
`eq:hunderlinesconverging` and Theorem 1.6(ii) (`enu:convtomixture`). -/
theorem randomTimeLaw_eq_occupationLaw_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g)
    (ν : ProbabilityMeasure (HeightTuple N)) (T : Ioi (0 : ℝ)) :
    randomTimeLaw D g hD hg P Z W hW hZ hgc ν T =
      @occupationLaw _ _ (kernel D g hD hg P Z W hW hZ hgc)
        (kernel_probability_provider D g hD hg P Z W hW hZ hgc)
        (oneTimeLaw D g hD hg P Z W hW hZ hgc ν 0) T := by
  let M := ν.toMeasure.prod (regularSampleLaw P Z W hW hZ).toMeasure
  let ν₀ := oneTimeLaw D g hD hg P Z W hW hZ hgc ν 0
  let K := kernel D g hD hg P Z W hW hZ hgc
  let F := fun p : ℝ≥0 × (HeightTuple N × physicalSamples P Z) =>
    process D g hD hg P Z p.1 p.2
  have hF : Measurable F := process_measurable D g hD hg P Z hZ.1 hgc
  have htime : Measurable Real.toNNReal := measurable_real_toNNReal
  -- The time-zero Markov transition on the whole space gives each fixed-time law.
  obtain ⟨_, _, _, hmarkov⟩ := (projectedEvolution_markov D g hD hg P Z W hW hZ hgc ν).2
  have hzero : ν₀.toMeasure = Measure.map (process D g hD hg P Z 0) M := rfl
  have htransition (t : ℝ≥0) :
      Measure.map (fun x => F (t, x)) M = ν₀.toMeasure.bind (timeSlice K t) := by
    rw [hzero]
    simpa only [Measure.restrict_univ, tsub_zero] using
      hmarkov 0 t (zero_le : 0 ≤ t) univ MeasurableSet.univ
  -- Pushing the uniform law to nonnegative times preserves the independent product.
  let τ := (uniformTime T).toMeasure
  have hprod :
      (τ.map Real.toNNReal).prod M = Measure.map (Prod.map Real.toNNReal id) (τ.prod M) := by
    simpa only [Measure.map_id] using Measure.map_prod_map τ M htime measurable_id
  have hmap :
      (randomTimeLaw D g hD hg P Z W hW hZ hgc ν T).toMeasure =
        Measure.map F ((τ.map Real.toNNReal).prod M) := by
    rw [hprod, Measure.map_map hF (htime.prodMap measurable_id)]
    rfl
  -- Integrate the fixed-time transition to obtain the occupation law.
  apply ProbabilityMeasure.toMeasure_injective
  rw [hmap]
  exact map_prod_eq_bind_of_timeSlice (τ.map Real.toNNReal) M ν₀.toMeasure F hF K htransition

end PathLaws.KS.ProjectedFeller
