module

public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolutionMeasurable
public import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamplesProbability
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology PathLaws.KS.SpaceInstances PathLaws.KS.ProjectedFeller

open ProjectedFeller

/-- The fixed-input physical height is almost everywhere measurable. This is the
identity-projection case of `projectedEvolution_measurable` from `prop:projected-feller`. -/
theorem aemeasurable_physical_height_at_time
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (f : HeightProfile) (t : Ici (0 : ℝ)) :
    AEMeasurable (fun ω => H ω (f, ⟨(0, t.1), t.2⟩)) P := by
  let S := physicalSamples P Z
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  -- The regular physical samples have full measure.
  have hfull : ∀ᵐ ω ∂P, ω ∈ S := by
    let : IsProbabilityMeasure (P.comap (Subtype.val : S → Ω)) :=
      physicalSamples_probability P Z W hW hZ
    have hmass : P S = 1 := by
      simpa only [comap_subtype_coe_apply hS, Set.image_univ, Subtype.range_coe] using
        (measure_univ : (P.comap (Subtype.val : S → Ω)) univ = 1)
    exact (mem_ae_iff_prob_eq_one hS).2 hmass
  rw [← Measure.restrict_eq_self_of_ae_mem hfull, aemeasurable_restrict_iff_comap_subtype hS]
  let g : HeightTuple 1 → Fin 1 → ℝ := fun _ => 0
  have hg : ∀ F c, c ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) → g (shift F c) = g F + c := by
    intro F c hc
    change (0 : Fin 1 → ℝ) = 0 + c
    rw [(Submodule.mem_bot ℝ).mp hc, add_zero]
  let st : {st : ℝ × ℝ // st.1 ≤ st.2} := ⟨(0, t.1), t.2⟩
  let initial : HeightTuple 1 := fun _ => f
  let U (ω : S) := projectedEvolution ⊥ g (fun _ => Submodule.zero_mem _) hg P Z ω
    st initial
  -- Use the unshifted coordinate of the measurable projected evolution.
  have hmU : Measurable U :=
    (projectedEvolution_measurable ⊥ g (fun _ => Submodule.zero_mem _) hg P Z hZ.1
      continuous_const).comp
        ((measurable_const : Measurable (fun _ : S => (initial, st))).prodMk measurable_id)
  have hm : Measurable (fun ω : S => (U ω).1 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (measurable_subtype_coe.comp hmU)
  refine hm.aemeasurable.congr ?_
  have hphys := (ae_restrict_iff_subtype hS).mp (hH.filter_mono (ae_mono Measure.restrict_le_self))
  filter_upwards [hphys] with ω hω
  have heq := (physicalEvolution_characterization_of_unique (Z ω.1)
    (sample_has_evolution ω)).2 (H ω.1) hω
  -- Uniqueness identifies the measurable model with the supplied solution.
  calc
    (U ω).1 0 = physicalEvolution (Z ω.1) (sample_has_evolution ω) (f, st) := by
      apply Subtype.ext
      funext x
      change (physicalEvolution (Z ω.1) _ (f, st)).1 x + -(0 : ℝ) = _
      rw [neg_zero, add_zero]
    _ = H ω.1 (f, st) := (congrFun heq (f, st)).symm

end PathLaws.KS

end
