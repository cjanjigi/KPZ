module

public import PathLaws.Frozen.KS.Mixing.WeightedVContinuous
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedContinuous
public import PathLaws.Frozen.KS.VShapeLimits.EvolutionDecomposition
public import PathLaws.Frozen.KS.VShapeLimits.EvolvedCenteredMixingV
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedDecompositionTight
public import PathLaws.Provider.KS.VShapeLimits.VshapeTightAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.SpaceInstances PathLaws.KS.ProjectedFeller

/-- Dunlap–Sørensen, `thm:whatcanyouconvergeto`, part `enu:Vtight`. By `eq:tildeVreln`,
the pinned V-shaped profile is a continuous weighted mixture of the tight pinned pair. -/
theorem vshape_tight_provider
    (θ : Ioi (0 : ℝ)) (f : ↥(V θ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    let h := fun (t : Ici (0 : ℝ)) ω => pinnedEvolvedProfile (H ω) f.1 0 t.1 t.2
    (∀ t, AEMeasurable (h t) P) ∧ IsTightMeasureSet (range fun t => P.map (h t)) := by
  let p := (decomposition θ f).1
  let h (t : Ici (0 : ℝ)) ω := pinnedEvolvedProfile (H ω) f.1 0 t.1 t.2
  let q (t : Ici (0 : ℝ)) ω := pinnedEvolvedPair (H ω) p 0 t.1 t.2
  have hpin : Measurable (spatialCenterPinned 0) :=
    (spatialCenter_pinned_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hm (t : Ici (0 : ℝ)) : AEMeasurable (h t) P :=
    hpin.comp_aemeasurable (aemeasurable_physical_height_at_time P W hW Z hZ H hH f.1 t)
  -- Proposition 2.11 and continuity on bounded time intervals give tightness of the pair.
  obtain ⟨hmq, hq⟩ := pinned_evolved_decomposition_tight θ f P W hW Z hZ H hH
  change (∀ t, AEMeasurable (h t) P) ∧ IsTightMeasureSet (range fun t => P.map (h t))
  refine ⟨hm, isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_⟩
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hq ε hε
  -- The weight interval is compact and the pinned weighted mixture is continuous.
  let mix (x : Icc (0 : ℝ) 1 × (HeightState × HeightState)) := pinnedWeightedV x.1 x.2
  have hmix : Continuous mix :=
    (weightedV_continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _
  let B := mix '' ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ K)
  have hB : IsCompact B := (isCompact_univ.prod hK).image hmix
  refine ⟨B, hB, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hbound := hmass (P.map (q t)) (mem_range_self t)
  rw [Measure.map_apply_of_aemeasurable (hm t) hB.isClosed.measurableSet.compl]
  rw [Measure.map_apply_of_aemeasurable (hmq t) hK.isClosed.measurableSet.compl] at hbound
  apply le_trans (measure_mono_ae ?_) hbound
  filter_upwards [hH] with ω hω
  intro ht hmem
  -- Evolve the decomposition and then use the centered log-sum identity.
  let e := evolvedPair (H ω) p 0 t.1 t.2
  let ξ := centeredMixingWeight e.1 e.2
  have hevol := evolution_decomposition θ f (Z ω) (H ω) hω 0 t.1 t.2
  have hcenter : h t ω = mix (ξ, q t ω) := by
    change spatialCenterPinned 0 (H ω (f.1, ⟨(0, t.1), t.2⟩)) = _
    rw [hevol]
    exact evolved_centered_mixingV (H ω) p.1 p.2 0 t.1 t.2
  exact ht ⟨(ξ, q t ω), ⟨mem_univ _, hmem⟩, hcenter.symm⟩

end PathLaws.KS

end
