module

public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import KPZErgodicity.AppendixC.FieldCarriers
public import PathLaws.Frozen.KS.GreenSymmetries.MeasurableContinuousGreen
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedContinuous
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace


@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory Set Topology
open scoped ENNReal PathLaws.KS.ProjectedFeller

private theorem tight_continuous_path_evaluations
    {Ω T E : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [CompactSpace T]
    [LocallyCompactSpace T] [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace C(T, E)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → C(T, E)) (hg : AEMeasurable g P) :
    IsTightMeasureSet (range fun t : T => P.map (fun ω => g ω t)) := by
  -- Choose a compact set of paths with small complement under the path law.
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  have hpath := isTightMeasureSet_singleton (μ := P.map g)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hpath ⊢
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := hpath ε hε
  -- Joint evaluation of the compact set of paths over the whole time interval is compact.
  let ev : C(T, E) × T → E := fun a => a.1 a.2
  have hev : Continuous ev := continuous_eval
  let L := ev '' (K ×ˢ (univ : Set T))
  have hL : IsCompact L := (hK.prod isCompact_univ).image hev
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨t, rfl⟩
  -- A path in K has every evaluation in L, so the same probability bound works at every time.
  have hmap : AEMeasurable (fun ω => g ω t) P :=
    (ContinuousMap.measurable_eval t).comp_aemeasurable hg
  have hbound := hmass _ (mem_singleton (P.map g))
  rw [Measure.map_apply_of_aemeasurable hg hK.measurableSet.compl] at hbound
  change (P.map (fun ω => g ω t)) Lᶜ ≤ ε
  rw [Measure.map_apply_of_aemeasurable hmap hL.measurableSet.compl]
  refine (measure_mono ?_).trans hbound
  intro ω hω
  exact fun hk => hω ⟨(g ω, t), ⟨hk, mem_univ _⟩, rfl⟩

private theorem continuous_height_profile_readout :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  change Continuous[ckpzTopology, _] _
  apply continuous_iff_le_induced.mpr
  rw [ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem aemeasurable_evolved_height
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (f : HeightProfile) (t : Ici (0 : ℝ)) :
    AEMeasurable (fun ω => H ω (f, ⟨(0, t.1), t.2⟩)) P := by
  by_cases ht : 0 < t.1
  · -- Test measurability on the continuous height profile and its spatial evaluations.
    have : PolishSpace HeightProfile := ckpz_topology_polish.2
    let readout : HeightProfile → C(ℝ, ℝ) := fun u => ⟨u.1, u.2.1⟩
    have hemb : MeasurableEmbedding readout :=
      continuous_height_profile_readout.measurable.measurableEmbedding
        (fun _ _ h => Subtype.ext (congrArg ContinuousMap.toFun h))
    apply hemb.aemeasurable_comp_iff.mp
    apply NullMeasurable.aemeasurable
    change Measurable (fun ω : NullMeasurableSpace Ω P => readout (H ω (f, ⟨(0, t.1), t.2⟩)))
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    -- At strict times the measurable Green kernel gives the integrable physical convolution.
    let q (y : ℝ) : ↥strictTimeOrderedQuadruples := ⟨(0, y, t.1, x), ht⟩
    have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
    have hkernel : Measurable (fun a : Ω × ℝ => physicalGreen (Z a.1) t.1 x 0 a.2 ht) :=
      continuous_eval.measurable.comp
        (((measurable_continuousGreen.comp hZ.1).comp measurable_fst).prodMk
          (hq.measurable.comp measurable_snd))
    have hconv : Measurable (fun ω =>
        ∫ y, physicalGreen (Z ω) t.1 x 0 y ht * Real.exp (f.1 y)) :=
      ((hkernel.mul ((Real.continuous_exp.comp f.2.1).measurable.comp
        measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    refine (hconv.log.nullMeasurable.congr ?_).measurable'
    filter_upwards [hH] with ω hω
    exact (hω.2.1 f 0 t.1 ht x).2.2.symm
  · -- At time zero the height is the deterministic initial datum.
    have hzero : t = ⟨0, le_rfl⟩ := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2)
    subst t
    refine (aemeasurable_const (b := f)).congr ?_
    filter_upwards [hH] with ω hω
    exact (hω.1 f 0).symm

private theorem continuous_pinned_evolved_pair (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (p : HeightProfile × HeightProfile) {A : ℝ} :
    Continuous (fun t : Icc (0 : ℝ) A => pinnedEvolvedPair H p 0 t.1 t.2.1) := by
  have hroom : Continuous (fun t : Icc (0 : ℝ) A =>
      (⟨(0, t.1), t.2.1⟩ : {st : ℝ × ℝ // st.1 ≤ st.2})) :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
  have hpin : Continuous (spatialCenterPinned 0) :=
    spatialCenter_pinned_continuous.comp (continuous_const.prodMk continuous_id)
  have hheight : Continuous H := hH.2.2
  exact ((hpin.comp hheight).comp (continuous_const.prodMk hroom)).prodMk
    ((hpin.comp hheight).comp (continuous_const.prodMk hroom))

/-- Dunlap–Sørensen, `thm:whatcanyouconvergeto`, part `enu:Vtight`, with KS-E27.
The physical pinned pair has measurable evaluations and tight laws on each bounded
interval. The compact path argument uses `spatialCenter_pinned_continuous` with
the common continuity event in `is_physical_evolution`. -/
theorem pinned_evolved_pair_bounded_tight
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (p : HeightProfile × HeightProfile) :
    (∀ t : Ici (0 : ℝ), AEMeasurable (fun ω => pinnedEvolvedPair (H ω) p 0 t.1 t.2) P) ∧
    (∀ A : ℝ, IsTightMeasureSet (range fun t : Icc (0 : ℝ) A =>
      P.map (fun ω => pinnedEvolvedPair (H ω) p 0 t.1 t.2.1))) := by
  -- The fixed-time physical formula gives measurable evaluations.
  have hpin : Continuous (spatialCenterPinned 0) :=
    spatialCenter_pinned_continuous.comp (continuous_const.prodMk continuous_id)
  have heval (t : Ici (0 : ℝ)) :
      AEMeasurable (fun ω => pinnedEvolvedPair (H ω) p 0 t.1 t.2) P :=
    (hpin.measurable.comp_aemeasurable (aemeasurable_evolved_height P W Z hZ H hH p.1 t)).prodMk
      (hpin.measurable.comp_aemeasurable (aemeasurable_evolved_height P W Z hZ H hH p.2 t))
  refine ⟨heval, fun A => ?_⟩
  let E := HeightState × HeightState
  let T := Icc (0 : ℝ) A
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let : UniformSpace E := (inferInstance : MetricSpace E).toUniformSpace
  let : TopologicalSpace E := UniformSpace.toTopologicalSpace
  have : CompleteSpace C(T, E) := ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace
  have : PolishSpace C(T, E) := ⟨⟩
  let eval (t : T) (ω : Ω) := pinnedEvolvedPair (H ω) p 0 t.1 t.2.1
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t : T => eval t ω) :=
    hH.mono fun ω hω => continuous_pinned_evolved_pair (Z ω) (H ω) hω p
  -- Package the paths on the common continuity event, with a constant path on its complement.
  let g (ω : Ω) : C(T, E) :=
    ContinuousMap.mkD (fun t => eval t ω)
      (ContinuousMap.const T (spatialCenterPinned 0 p.1, spatialCenterPinned 0 p.2))
  have heq (t : T) : (fun ω => g ω t) =ᵐ[P] eval t :=
    hcont.mono fun _ hω => ContinuousMap.mkD_apply_of_continuous hω
  -- Evaluation measurability on the completed sample space yields an a.e.-measurable path.
  have hg : AEMeasurable g P :=
    PathLaws.aemeasurable_continuousMap_of_eval fun t =>
      (heval ⟨t.1, t.2.1⟩).congr (heq t).symm
  have htight := tight_continuous_path_evaluations P g hg
  have hlaw (t : T) : P.map (fun ω => g ω t) = P.map (eval t) := Measure.map_congr (heq t)
  simpa only [hlaw] using htight

end PathLaws.KS

end
