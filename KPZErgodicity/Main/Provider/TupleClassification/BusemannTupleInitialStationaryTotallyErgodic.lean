module

public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleEvolution
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleClassCutProductLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureShift
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClass
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClasses
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassLaw
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.TupleClassification.IsTupleEvolution
public import KPZErgodicity.Frozen.Main.TupleClassification.TupleEvolution
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreen
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreenLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassCutLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.TuplePathLaw
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.CanonicalNoise.Model
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.Main.Markov.QuotientSlabObservation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped NNReal

local instance : MeasurableSpace SignedCocycle := signedCocycleSigma

/-- At a fixed positive time, the physical future Green field determines the
normalized spatial slab (`Sst` and `GreensCDRP.sheGreen`). -/
noncomputable def tupleFutureNormalizedSlab (t : ℝ) (ht : 0 < t)
    (g : C(TupleFutureGreenDomain 0, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun xy => g ⟨⟨(0, xy.1, t, xy.2), ht⟩, le_rfl⟩ /
    GreensCDRP.heat t (xy.2 - xy.1), by
      apply Continuous.div
      · exact g.continuous.comp (by fun_prop)
      · exact (GreensCDRP.HeatKernel.continuous_heat_space t).comp (by fun_prop)
      · intro xy
        exact (GreensCDRP.HeatKernel.heat_pos ht _).ne'⟩

/-- The normalized slab readout is measurable in the physical future Green
field (`Sst`, `tupleFutureGreen`). -/
theorem measurable_tupleFutureNormalizedSlab (t : ℝ) (ht : 0 < t) :
    Measurable (tupleFutureNormalizedSlab t ht) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro xy
  exact (ContinuousMap.measurable_eval _).div_const _

/-- The physical-field readout recovers the literal normalized Green slab
(`Sst`, `GreensCDRP.sheGreen`). -/
theorem tupleFutureNormalizedSlab_eq (z : GreensCDRP.NormalizedGreenFunction)
    (t : ℝ) (ht : 0 < t) :
    tupleFutureNormalizedSlab t ht (tupleFutureGreen z 0) =
      normalizedGreenTimeSlab z 0 t ht := by
  ext xy
  change (GreensCDRP.heat (t - 0) (xy.2 - xy.1) *
    z (⟨(0, xy.1, t, xy.2), ht.le⟩, 1)) /
    GreensCDRP.heat t (xy.2 - xy.1) = _
  rw [sub_zero, mul_div_cancel_left₀ _ (GreensCDRP.HeatKernel.heat_pos ht _).ne']
  rfl

-- Extend one spatial slab to the normalized-field carrier for fixed-time evolution.
private def tupleSpatialProjection : C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ × ℝ) :=
  ⟨fun p => (p.1.1.2.1, p.1.1.2.2.2), by fun_prop⟩

private def tupleSpatialExtension (g : C(ℝ × ℝ, ℝ)) : GreensCDRP.NormalizedGreenFunction :=
  g.comp tupleSpatialProjection

-- At the prescribed slab, the superposition sees the same kernel.
private theorem tuple_radonEvolution_spatialExtension
    (z : GreensCDRP.NormalizedGreenFunction) (t : ℝ) (ht : 0 < t)
    (f : AppendixD.Radon) :
    radonEvolution (tupleSpatialExtension (normalizedGreenTimeSlab z 0 t ht))
      ⟨(0, t), ht.le⟩ f = radonEvolution z ⟨(0, t), ht.le⟩ f := by
  have hshe (μ : Measure ℝ) : sheEvolution
      (tupleSpatialExtension (normalizedGreenTimeSlab z 0 t ht)) t 0 ht.le μ =
      sheEvolution z t 0 ht.le μ := by
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left ht]
    apply congrArg (volume.withDensity)
    funext x
    unfold GreensCDRP.superposition
    exact lintegral_congr (fun _ => rfl)
  cases f with
  | inl μ => exact congrArg radonState (hshe μ.1.1)
  | inr _ => rfl

-- The spatial slab and a Radon representative give a Borel evolved representative.
private theorem measurable_tuple_spatial_radonEvolution (t : ℝ) (ht : 0 < t) :
    Measurable (fun p : C(ℝ × ℝ, ℝ) × AppendixD.Radon =>
      radonEvolution (tupleSpatialExtension p.1) ⟨(0, t), ht.le⟩ p.2) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  have hval : Continuous (Subtype.val : AppendixD.FullSupportMeasure →
      AppendixD.PositiveRadonMeasure) := continuous_induced_dom
  have hmeasure : Measurable (fun μ : AppendixD.FullSupportMeasure => μ.1.1) :=
    AppendixD.measurable_positiveRadon_to_measure.comp hval.measurable
  have hext : Measurable tupleSpatialExtension :=
    (ContinuousMap.continuous_precomp tupleSpatialProjection).measurable
  have hleft : Measurable (fun p : C(ℝ × ℝ, ℝ) × AppendixD.FullSupportMeasure =>
      radonEvolution (tupleSpatialExtension p.1) ⟨(0, t), ht.le⟩ (Sum.inl p.2)) :=
    measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure (hext.comp measurable_fst)
        (hmeasure.comp measurable_snd) (fun p => p.2.1.2) 0 t ht.le)
  have hright : Measurable (fun p : C(ℝ × ℝ, ℝ) × Unit =>
      radonEvolution (tupleSpatialExtension p.1) ⟨(0, t), ht.le⟩ (Sum.inr p.2)) :=
    measurable_const
  have hinl : MeasurableEmbedding (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inl.measurableEmbedding
  have hinr : MeasurableEmbedding (Sum.inr : Unit → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inr.measurableEmbedding
  have hcover : Set.univ ⊆
      Set.range (Prod.map (id : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
        (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon)) ∪
      Set.range (Prod.map (id : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
        (Sum.inr : Unit → AppendixD.Radon)) := by
    rintro ⟨g, μ | u⟩ _
    · exact Or.inl ⟨(g, μ), rfl⟩
    · exact Or.inr ⟨(g, u), rfl⟩
  exact Measurable.of_union_range_cover (MeasurableEmbedding.id.prodMap hinl)
    (MeasurableEmbedding.id.prodMap hinr) hcover hleft hright

-- The whole tuple path is read from one future field and one initial tuple.
private theorem exists_tupleFuture_evolution_readout {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q')
    (hzero : ∀ ω s q, S ω ⟨(s, s), le_rfl⟩ q = q) (n : ℕ) :
    ∃ F : (RadonTuple n × C(TupleFutureGreenDomain 0, ℝ)) → ℝ≥0 → RadonTuple n,
      Measurable F ∧ ∀ ω q t,
        F (q, tupleFutureGreen (Z ω) 0) t = tupleEvolution S ω ⟨(0, t), t.2⟩ q := by
  classical
  obtain ⟨σ, hσ, hsection⟩ := exists_borel_radon_section_provider
  let F : (RadonTuple n × C(TupleFutureGreenDomain 0, ℝ)) → ℝ≥0 → RadonTuple n :=
    fun p t i => if ht : 0 < (t : ℝ) then
      AppendixD.quotientProjection (radonEvolution
        (tupleSpatialExtension (tupleFutureNormalizedSlab t ht p.2))
        ⟨(0, t), ht.le⟩ (σ (p.1 i)))
      else p.1 i
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    by_cases ht : 0 < (t : ℝ)
    · have hp : Measurable (fun p : RadonTuple n × C(TupleFutureGreenDomain 0, ℝ) =>
          (tupleFutureNormalizedSlab t ht p.2, σ (p.1 i))) :=
        ((measurable_tupleFutureNormalizedSlab t ht).comp measurable_snd).prodMk
          (hσ.comp ((measurable_pi_apply i).comp measurable_fst))
      have hm := (continuous_coinduced_rng : Continuous AppendixD.quotientProjection).measurable.comp
        ((measurable_tuple_spatial_radonEvolution t ht).comp hp)
      simpa only [F, dite_eq_left ht, Function.comp_def] using hm
    · simpa only [F, dite_eq_right ht, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_fst : Measurable
          (Prod.fst : RadonTuple n × C(TupleFutureGreenDomain 0, ℝ) → RadonTuple n))
  refine ⟨F, hF, ?_⟩
  intro ω q t
  funext i
  by_cases ht : 0 < (t : ℝ)
  · simp only [F, dite_eq_left ht, tupleFutureNormalizedSlab_eq,
      tuple_radonEvolution_spatialExtension, tupleEvolution]
    exact ((hgraph ω ⟨(0, t), t.2⟩ (q i) _).mp ⟨σ (q i), hsection _, rfl⟩).symm
  · have hz : t = 0 := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2)
    subst t
    dsimp only [F, tupleEvolution]
    rw [dite_eq_right (show ¬ (0 : ℝ) < ((0 : ℝ≥0) : ℝ) by simp only [NNReal.coe_zero, lt_self_iff_false, not_false_eq_true])]
    exact (hzero ω 0 (q i)).symm

-- The strict future restriction is measurable by its continuous-map evaluations.
private theorem measurable_tupleFutureGreen {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z) :
    Measurable (fun ω => tupleFutureGreen (Z ω) 0) := by
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (TupleFutureGreenDomain 0) :=
    (show IsClosed {q : ↥GreensCDRP.strictTimeOrderedQuadruples | (0 : ℝ) ≤ q.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  change Measurable (fun ω => GreensCDRP.heat (q.1.1.2.2.1 - q.1.1.1)
    (q.1.1.2.2.2 - q.1.1.2.1) * Z ω
      (⟨q.1.1, (show q.1.1.1 ≤ q.1.1.2.2.1 from q.1.2.le)⟩, 1))
  exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ)

set_option linter.unusedVariables false in
/-- `mc780`: the tuple-evolution dependency identifies the actual forward
Busemann path with the same quotient evolution at every time. The assumed
`busemann_tuple_evolution` is produced by `KM-PROVE-MAIN-TUPLE-EVOLUTION`. -/
theorem busemann_tuple_forward_evolution_of_deps
    (h_evolution : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ),
      ∀ᵐ ω ∂busemannTupleSampleMeasure P.1 B lam,
        ∀ st : ForwardTimes, is_tuple_evolution (Z ω.1) st
          (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.1))
          (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.2)))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ)
    (S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1))
    (hgraph : ∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') :
    ∀ᵐ ω ∂busemannTupleSampleMeasure P.1 B lam,
      (fun t : ℝ≥0 => continuousTupleClass
        (busemannTupleState lam ⟨B ω.1, ω.2⟩ t)) =
      (fun t : ℝ≥0 => tupleEvolution S ω.1 ⟨(0, t), t.2⟩
        (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ 0))) := by
  -- The dependency gives all forward-time relations on a single event.
  filter_upwards [h_evolution ι P W hW hrecall Z hZ B hB n lam] with ω hω
  funext t i
  -- Apply the quotient graph to each coordinate, with the same noise sample.
  exact ((hgraph ω.1 ⟨(0, t), t.2⟩ _ _).mp (hω ⟨(0, t), t.2⟩ i)).symm

/-- The supplied canonical Green field has a jointly measurable quotient evolution
(`Sst`), by `exists_measurable_quotient_evolution_provider`. -/
theorem exists_canonical_busemann_quotient_evolution
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ω s q, S ω ⟨(s, s), le_rfl⟩ q = q := by
  -- Construct the canonical model with the prescribed noise.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  obtain ⟨_, _, _, M, _, _, hMP, hMW, _⟩ :=
    exists_canonical_ergodicity_models_aux ι U R P W G hW hrecall hG
  -- Replace only its Green field by the supplied completed field.
  have hZ' : GreensCDRP.IsNormalizedGreenField M.probability M.noise Z := by
    rw [hMP, hMW]
    exact hZc
  let M' : AppendixCExtension.SHEModel HermiteSobolev.HDual :=
    { M with green := Z, rnField := hZ' }
  obtain ⟨S, hgraph, hmeas, hzero, _⟩ := exists_measurable_quotient_evolution_provider M'
  exact ⟨S, hgraph, hmeas, hzero⟩

/-- The initial Busemann tuple class is a probability law supported on continuous
classes (`thm:inv-n.i`), using `busemann_tuple_stationary_totally_ergodic_provider`. -/
theorem busemann_tuple_class_law_probability_and_support
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (busemannTupleClassLaw P.1 B lam 0) ∧
    busemannTupleClassLaw P.1 B lam 0 (continuousTupleClasses n) = 1 := by
  let μ := busemannTuplePathLaw P.1 B lam
  let F : (ℝ → Fin n → AppendixCExtension.State) → RadonTuple n :=
    fun p => continuousTupleClass (p 0)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact continuous_continuousStateClass.measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply (0 : ℝ)))
  let : IsProbabilityMeasure μ :=
    (busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam).2.2.2.1
  have hclasses : MeasurableSet (continuousTupleClasses n) := by
    change MeasurableSet {q : RadonTuple n | ∀ i, q i ∈ continuousClasses}
    have heq : {q : RadonTuple n | ∀ i, q i ∈ continuousClasses} =
        ⋂ i : Fin n, (fun q : RadonTuple n => q i) ⁻¹' continuousClasses := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact MeasurableSet.iInter (fun i : Fin n =>
      (measurable_pi_apply i) radon_state_spaces_borel_provider.2.2.1)
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  · change Measure.map F μ (continuousTupleClasses n) = 1
    rw [Measure.map_apply hF hclasses]
    have heq : F ⁻¹' continuousTupleClasses n = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p i
      exact ⟨p 0 i, rfl⟩
    rw [heq, measure_univ]

/-- The forward quotient image of the stationary Busemann tuple path is stationary
and ergodic under each positive shift (`thm:inv-n.i`, `Sols-n`), by the accepted
`busemann_tuple_stationary_totally_ergodic_provider`. -/
theorem busemann_tuple_forward_class_stationary_totally_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r)
      (Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam))
      (Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam))) ∧
    ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r)
      (Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam)) := by
  -- The class map is measurable coordinate by coordinate.
  let F : (ℝ → Fin n → AppendixCExtension.State) → ℝ≥0 → RadonTuple n :=
    fun p t => continuousTupleClass (p t)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    exact continuous_continuousStateClass.measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply (t : ℝ)))
  have hshift (r : ℝ≥0) : Measurable (tupleFutureShift r :
      (ℝ≥0 → RadonTuple n) → ℝ≥0 → RadonTuple n) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  have hcomm (r : ℝ≥0) : (fun p => F (tupleTimeShift (r : ℝ) p)) =ᵐ[busemannTuplePathLaw P.1 B lam]
      (fun p => tupleFutureShift r (F p)) := by
    filter_upwards with p
    funext t i
    rfl
  -- The factor intertwines the two-sided shift with restriction to forward times.
  have ht := busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
  constructor
  · intro r
    exact ErgodicTheory.measurePreserving_ae_factor _ _ _ F (ht.2.2.2.2.2.1 r)
      (hshift r) hF (hcomm r)
  · intro r hr
    exact ErgodicTheory.ergodic_ae_factor _ _ _ F
      (ht.2.2.2.2.2.2.1 r (ne_of_gt (by exact_mod_cast hr)))
      (hshift r) hF (hcomm r)

set_option linter.unusedVariables false in
/-- The initial Busemann tuple and its forward quotient law are stationary and
totally ergodic (`Sols-n`, `thm:inv-n.i`). The assumptions are the frozen
`busemann_tuple_evolution` from `KM-PROVE-MAIN-TUPLE-EVOLUTION` and
`busemann_tuple_class_cut_product_law` from `KM-PROVE-MAIN-TUPLE-CLASS-CUT`. -/
theorem busemann_tuple_initial_stationary_totally_ergodic_provider_of_deps
    (h_evolution : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ),
      ∀ᵐ ω ∂busemannTupleSampleMeasure P.1 B lam,
        ∀ st : ForwardTimes, is_tuple_evolution (Z ω.1) st
          (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.1))
          (continuousTupleClass (busemannTupleState lam ⟨B ω.1, ω.2⟩ st.1.2)))
    (h_cut : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B)
      (n : ℕ) (lam : Fin n → ℝ) (T : ℝ),
      busemannTupleClassCutLaw P.1 Z B lam T =
        (busemannTupleClassLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (busemannTupleClassLaw P.1 B lam 0) ∧
    busemannTupleClassLaw P.1 B lam 0 (continuousTupleClasses n) = 1 ∧
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
          tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
            (HermiteSobolev.completedMeasure P.1)
            (busemannTupleClassLaw P.1 B lam 0) S ∧
      (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S)) ∧
      ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let ν := busemannTupleClassLaw P.1 B lam 0
  let ρ := busemannTupleSampleMeasure P.1 B lam
  have hi := busemann_tuple_class_law_probability_and_support ι P W hW hrecall Z hZ B hB n lam
  let : IsProbabilityMeasure ν := hi.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨S, hg, hm, hz⟩ := exists_canonical_busemann_quotient_evolution ι P W hW hrecall Z hZ
  obtain ⟨F, hF, hFvalue⟩ := exists_tupleFuture_evolution_readout Z S hg hz n
  let G : HermiteSobolev.HDual → C(TupleFutureGreenDomain 0, ℝ) := fun ω => tupleFutureGreen (Z ω) 0
  have hG : Measurable G := measurable_tupleFutureGreen Z hZc.1
  let X : BusemannTupleSample P.1 B lam → ℝ → Fin n → AppendixCExtension.State :=
    fun ω => busemannTupleState lam ⟨B ω.1, ω.2⟩
  have hX : Measurable X := (busemannTupleState_measurable lam).comp
    ((hB.1.comp measurable_subtype_coe).subtype_mk)
  let C : (ℝ → Fin n → AppendixCExtension.State) → ℝ≥0 → RadonTuple n :=
    fun p t => continuousTupleClass (p t)
  have hC : Measurable C := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    exact continuous_continuousStateClass.measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply (t : ℝ)))
  let J : BusemannTupleSample P.1 B lam → RadonTuple n × C(TupleFutureGreenDomain 0, ℝ) :=
    fun ω => (continuousTupleClass (X ω 0), G ω.1)
  have hJ : Measurable J := by
    have hclass : Measurable (fun ω => continuousTupleClass (X ω 0)) := by
      apply Measurable.of_eval
      intro i
      exact continuous_continuousStateClass.measurable.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℝ)).comp hX))
    exact hclass.prodMk (hG.comp measurable_subtype_coe)
  have hcutlaw : Measure.map J ρ = ν.prod (Measure.map G μ) := by
    have hc := h_cut ι P W hW hrecall Z hZ B hB n lam 0
    change Measure.map (fun p => (continuousTupleClass p.1, p.2))
      (Measure.map (fun ω : BusemannTupleSample P.1 B lam => (X ω 0, G ω.1)) ρ) = _ at hc
    have hpair : Measurable (fun ω : BusemannTupleSample P.1 B lam => (X ω 0, G ω.1)) :=
      ((measurable_pi_apply (0 : ℝ)).comp hX).prodMk (hG.comp measurable_subtype_coe)
    have hclass : Measurable (fun p : (Fin n → AppendixCExtension.State) ×
        C(TupleFutureGreenDomain 0, ℝ) => (continuousTupleClass p.1, p.2)) := by
      refine (Measurable.of_eval fun i => ?_).prodMk measurable_snd
      exact continuous_continuousStateClass.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    rw [Measure.map_map hclass hpair] at hc
    exact hc
  -- The evolution dependency identifies the actual path with the readout.
  have hpoint : (C ∘ X) =ᵐ[ρ] (F ∘ J) := by
    filter_upwards [busemann_tuple_forward_evolution_of_deps h_evolution ι P W hW hrecall Z hZ B hB n lam S hg] with ω hω
    apply hω.trans
    funext t
    exact (hFvalue ω.1 (continuousTupleClass (X ω 0)) t).symm
  let D : HermiteSobolev.HDual × RadonTuple n → ℝ≥0 → RadonTuple n :=
    fun p t => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2
  have hprod : Measure.map (fun p : HermiteSobolev.HDual × RadonTuple n => (p.2, G p.1))
      (μ.prod ν) = ν.prod (Measure.map G μ) := by
    calc
      _ = Measure.map Prod.swap (Measure.map (Prod.map G id) (μ.prod ν)) := by
        rw [Measure.map_map measurable_swap (hG.prodMap measurable_id)]
        rfl
      _ = _ := by
        rw [← Measure.map_prod_map μ ν hG measurable_id, Measure.map_id, Measure.prod_swap]
  have hK : Measurable (fun p : HermiteSobolev.HDual × RadonTuple n => (p.2, G p.1)) := by
    simpa only [Function.comp_def] using measurable_snd.prodMk (hG.comp measurable_fst)
  -- Push the cut law through the same readout on both probability spaces.
  have hlaw : Measure.map C (busemannTuplePathLaw P.1 B lam) = tuplePathLaw μ ν S := by
    change Measure.map C (Measure.map X ρ) = Measure.map D (μ.prod ν)
    rw [Measure.map_map hC hX, Measure.map_congr hpoint, ← Measure.map_map hF hJ, hcutlaw,
      ← hprod, Measure.map_map hF hK]
    apply congrArg (fun f => Measure.map f (μ.prod ν))
    funext p t
    exact hFvalue p.1 p.2 t
  -- Transport stationarity and ergodicity along the established identity.
  have hs := busemann_tuple_forward_class_stationary_totally_ergodic ι P W hW hrecall Z hZ B hB n lam
  change Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
    fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
    @tuplePathLaw (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)
      (@NullMeasurableSpace.instMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)
      (HermiteSobolev.completedMeasure P.1) n (busemannTupleClassLaw P.1 B lam 0) S at hlaw
  refine ⟨hi.1, hi.2, S, hg, hm, hlaw, ?_, ?_⟩
  · exact hlaw ▸ hs.1
  · exact hlaw ▸ hs.2

/-- The joint time-zero Busemann class law is stationary and totally ergodic
for the evolution in `Sols-n`. The proof takes the componentwise quotient of
the joint profile process supplied by `thm:tot-erg`; `mc780` propagates the
profiles, and `KE57` identifies the joint path law through cut factorization.
This proves `thm:inv-n.i` for the fixed slope tuple. -/
theorem busemann_tuple_initial_stationary_totally_ergodic_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (busemannTupleClassLaw P.1 B lam 0) ∧
    busemannTupleClassLaw P.1 B lam 0 (continuousTupleClasses n) = 1 ∧
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
          tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
            (HermiteSobolev.completedMeasure P.1)
            (busemannTupleClassLaw P.1 B lam 0) S ∧
      (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S)) ∧
      ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r)
        (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1)
          (busemannTupleClassLaw P.1 B lam 0) S) := by
  exact busemann_tuple_initial_stationary_totally_ergodic_provider_of_deps
    busemann_tuple_evolution_provider busemann_tuple_class_cut_product_law_provider
    ι P W hW hrecall Z hZ B hB n lam

end KPZErgodicity
end
