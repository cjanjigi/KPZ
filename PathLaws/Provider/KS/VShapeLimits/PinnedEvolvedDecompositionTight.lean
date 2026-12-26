module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.PairAttraction.PairForwardWeakLimit
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import Mathlib.MeasureTheory.Measure.Tight
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Provider.KS.VShapeLimits.PinnedEvolvedDecompositionTightAux
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.CompletePartialOrder


@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.PairAttractionInstances PathLaws.KS.ProjectedFeller

universe u

private theorem compact_closure_of_compact_bounded_closures_of_tendsto
    {E : Type*} [TopologicalSpace E] [T3Space E] (L : Ici (0 : ℝ) → E) (Q : E)
    (hLim : Tendsto (fun t : Ioi (0 : ℝ) => L ⟨t.1, t.2.le⟩) atTop (𝓝 Q))
    (hBound : ∀ A : ℝ,
      IsCompact (closure (range fun t : Icc (0 : ℝ) A => L ⟨t.1, t.2.1⟩))) :
    IsCompact (closure (range L)) := by
  classical
  -- A member of the cover that contains the limit also covers a closed neighborhood of it.
  have hQ : Q ∈ closure (range L) :=
    mem_closure_of_tendsto hLim (Eventually.of_forall fun _ => mem_range_self _)
  apply isCompact_of_finite_subcover
  intro ι U hU hcover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hQ)
  obtain ⟨V, hV, hVclosed, hVU⟩ :=
    exists_mem_nhds_isClosed_subset ((hU i).mem_nhds hi)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hLim hV)
  -- The closed neighborhood covers late times, while the bounded-time closure is compact.
  let K := closure (range fun t : Icc (0 : ℝ) A.1 => L ⟨t.1, t.2.1⟩)
  have hKsub : K ⊆ closure (range L) :=
    closure_mono (by
      rintro _ ⟨t, rfl⟩
      exact mem_range_self (f := L) ⟨t.1, t.2.1⟩)
  have hsub : closure (range L) ⊆ K ∪ V := by
    apply closure_minimal _ (isClosed_closure.union hVclosed)
    rintro _ ⟨t, rfl⟩
    by_cases ht : t.1 ≤ A.1
    · exact Or.inl (subset_closure (mem_range.mpr ⟨⟨t.1, t.2, ht⟩, rfl⟩))
    · have hAt : A.1 ≤ t.1 := le_of_not_ge ht
      exact Or.inr (hA ⟨t.1, A.2.trans_le hAt⟩ hAt)
  -- Add the cover element containing Q to a finite subcover of K.
  obtain ⟨s, hs⟩ := (hBound A.1).elim_finite_subcover U hU (hKsub.trans hcover)
  refine ⟨insert i s, ?_⟩
  intro v hv
  rcases hsub hv with hvK | hvV
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hvK)
    obtain ⟨hjmem, hjU⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hjmem, hjU⟩⟩
  · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hVU hvV⟩⟩

set_option linter.unusedVariables false in
/-- Dunlap–Sørensen, `thm:whatcanyouconvergeto`, part `enu:Vtight`, with KS-E27.
The pinned evolution from the decomposition in `lem:A_map` has measurable
evaluations and tight laws at all nonnegative times. The late-time input is the
full statement of `pair_forward_weak_limit` (`prop:spatially-homog-convergence`). -/
theorem pinned_evolved_decomposition_tight_provider_of_deps
    (θ : Ioi (0 : ℝ)) (f : ↥(V θ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (hForwardWeakLimit : ∀ (θ : Ioi (0 : ℝ)) {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
      (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
      (H : Ω → PhysicalHeightEvolution)
      (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)),
      ∃ (F : Ω → HeightState × HeightState) (Q : ProbabilityMeasure (HeightState × HeightState)),
        Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
        HasLaw F Q.1 P ∧
        (∀ᵐ ω ∂P, ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω))) ∧
        ∀ p ∈ Y θ, ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
          (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
          Tendsto L atTop (𝓝 Q)) :
    let h := fun (t : Ici (0 : ℝ)) ω => pinnedEvolvedPair (H ω) (decomposition θ f).1 0 t.1 t.2
    (∀ t, AEMeasurable (h t) P) ∧ IsTightMeasureSet (range fun t => P.map (h t)) := by
  -- The decomposed datum is in the attraction basin of Proposition 2.11.
  have hAdmissible : (decomposition θ f).1 ∈ Y θ := (decomposition θ f).2.1
  obtain ⟨_, Q, _, _, _, hForward⟩ := hForwardWeakLimit θ P W hW Z hZ H hH
  obtain ⟨Λ, hLaw, hLim⟩ := hForward (decomposition θ f).1 hAdmissible
  -- The compact path argument of KS-E27 supplies bounded-time tightness.
  obtain ⟨hMeas, hBound⟩ :=
    pinned_evolved_pair_bounded_tight P W Z hZ H hH (decomposition θ f).1
  refine ⟨hMeas, ?_⟩
  let E := HeightState × HeightState
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let h (t : Ici (0 : ℝ)) (ω : Ω) := pinnedEvolvedPair (H ω) (decomposition θ f).1 0 t.1 t.2
  -- Use a single family of probability laws for the bounded and late times.
  let L (t : Ici (0 : ℝ)) : ProbabilityMeasure E :=
    ⟨P.map (h t), (Measure.isProbabilityMeasure_map_iff (hMeas t)).2 inferInstance⟩
  have hL (t : Ioi (0 : ℝ)) : L ⟨t.1, t.2.le⟩ = Λ t :=
    Subtype.ext (hLaw t).map_eq
  have hBoundCompact (A : ℝ) :
      IsCompact (closure (range fun t : Icc (0 : ℝ) A => L ⟨t.1, t.2.1⟩)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hBound A using 1
    ext μ
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and]
    rfl
  have hCompact := compact_closure_of_compact_bounded_closures_of_tendsto L Q
    (by simpa only [hL] using hLim) hBoundCompact
  -- Prokhorov turns compactness of the full law closure into tightness.
  convert isTightMeasureSet_of_isCompact_closure hCompact using 1
  ext μ
  simp only [mem_range, exists_exists_eq_and]
  rfl

/-- Dunlap–Sørensen, `thm:whatcanyouconvergeto`, part `enu:Vtight`, with KS-E27.
The pinned pair evolved from a fixed decomposed V-shaped profile is measurable
at each time, and its laws over all nonnegative times are tight. The late-time
weak limit is supplied by `pair_forward_weak_limit` (`prop:spatially-homog-convergence`). -/
theorem pinned_evolved_decomposition_tight_provider
    (θ : Ioi (0 : ℝ)) (f : ↥(V θ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    let h := fun (t : Ici (0 : ℝ)) ω => pinnedEvolvedPair (H ω) (decomposition θ f).1 0 t.1 t.2
    (∀ t, AEMeasurable (h t) P) ∧ IsTightMeasureSet (range fun t => P.map (h t)) :=
  pinned_evolved_decomposition_tight_provider_of_deps θ f P W hW Z hZ H hH
    pair_forward_weak_limit

end PathLaws.KS

end
