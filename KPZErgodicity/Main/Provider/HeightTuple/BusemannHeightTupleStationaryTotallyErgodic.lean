module

public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleInitialStationaryTotallyErgodic
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Frozen.Main.HeightTuple.BusemannHeightTupleLaw
public import KPZErgodicity.Frozen.Main.HeightTuple.IsInvariantHeightTupleInitial
public import ErgodicTheory.AEFactor
public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import HermiteSobolev.Symmetry.TestActions
public import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.Frozen.Main.TupleClassification.TuplePathLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClasses
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureShift

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- The two-sided Busemann height tuple is stationary and totally ergodic, by the
coordinatewise logarithmic factor of `busemann_tuple_stationary_totally_ergodic_provider`
(`thm:KPZinv-n.i`). -/
private theorem busemann_height_tuple_two_sided_stationary_totally_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    IsProbabilityMeasure (busemannTuplePathLaw P.1 B lam) ∧
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannHeightTupleLaw P.1 B lam 0) ∧
    IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannHeightTuplePathLaw P.1 B lam) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannHeightTuplePathLaw P.1 B lam) := by
  -- The state tuple supplies the full domain event and fixed-shift properties.
  obtain ⟨_, hdom, _, hprob, _, hshift, herg, _, _⟩ :=
    busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
  let L : (ℝ → Fin n → AppendixCExtension.State) → ℝ → HeightTuple n :=
    fun p t i => logDensityState (p t i)
  have hlog : Measurable logDensityState :=
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have hL : Measurable L := Measurable.of_eval fun t =>
    Measurable.of_eval fun i => hlog.comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
  let : IsProbabilityMeasure (busemannTuplePathLaw P.1 B lam) := hprob
  have hheight : IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) := hheight
  have hinitial : IsProbabilityMeasure (busemannHeightTupleLaw P.1 B lam 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  refine ⟨hprob, hdom, hinitial, hheight, ?_, ?_⟩
  · -- Coordinatewise logarithms commute with every time shift.
    intro r
    have hs : Measurable (tupleTimeShift r : (ℝ → HeightTuple n) → ℝ → HeightTuple n) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    exact ErgodicTheory.measurePreserving_ae_factor _ (tupleTimeShift r) (tupleTimeShift r) L
      (hshift r) hs hL (ae_of_all _ fun _ => rfl)
  · -- The same factor preserves ergodicity for each fixed nonzero shift.
    intro r hr
    have hs : Measurable (tupleTimeShift r : (ℝ → HeightTuple n) → ℝ → HeightTuple n) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    exact ErgodicTheory.ergodic_ae_factor _ (tupleTimeShift r) (tupleTimeShift r) L
      (herg r hr) hs hL (ae_of_all _ fun _ => rfl)


/-- The canonical model can retain the supplied normalized Green field, by
`exists_canonical_ergodicity_models_provider` and completion of the Green-field law
(`sec:prob-space`, `thm:She1`). -/
private theorem exists_canonical_she_model_with_supplied_green
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z := by
  -- The canonical actions supply a completed model with the prescribed noise.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  obtain ⟨_, _, _, M, _, _, hMP, hMW, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U R P W G hW hrecall hG
  -- Completion preserves the supplied Green field and its noise law.
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  have hZmodel : GreensCDRP.IsNormalizedGreenField M.probability M.noise Z := by
    rw [hMP, hMW]
    exact hZc
  let M' : AppendixCExtension.SHEModel HermiteSobolev.HDual :=
    { M with green := Z, rnField := hZmodel }
  exact ⟨M', hMP, hMW, rfl⟩


/-- The quotient classes of the common-noise tuple solution have the tuple path
law, by `continuous_slice_evolution_provider` and `sample_probability_provider`
(`Sols-n`). -/
private theorem common_noise_tuple_class_path_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    {n : ℕ} (ν : Measure (Fin n → AppendixCExtension.State)) [IsProbabilityMeasure ν] :
    Measure.map (fun z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) =>
      fun t : ℝ≥0 => continuousTupleClass (fun i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i)))
      ((AppendixCExtension.sampleProbability M).prod ν) =
      tuplePathLaw M.probability (ν.map continuousTupleClass) S := by
  obtain ⟨_, hprob, hsample, _⟩ := AppendixCExtension.sample_probability_provider M
  let := hprob
  let e : (Fin n → AppendixCExtension.State) → RadonTuple n := continuousTupleClass
  have he : Measurable e := Measurable.of_eval fun i =>
    continuous_continuousStateClass.measurable.comp (measurable_pi_apply i)
  let b : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) → Ω × RadonTuple n :=
    Prod.map Subtype.val e
  have hb : Measurable b := measurable_subtype_coe.prodMap he
  -- Push the one sample and the entire initial tuple forward together.
  have hprod : Measure.map b ((AppendixCExtension.sampleProbability M).prod ν) =
      M.probability.prod (ν.map e) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe he, hsample]
  let a : Ω × RadonTuple n → (ℝ≥0 → RadonTuple n) :=
    fun z t => tupleEvolution S z.1 ⟨(0, t), t.2⟩ z.2
  have ha : Measurable a := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (hmeas ⟨(0, t), t.2⟩).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  -- At every coordinate and time the quotient graph identifies the same solution.
  have hpoint : (fun z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) =>
      fun t : ℝ≥0 => continuousTupleClass (fun i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i))) =
      a ∘ b := by
    funext z t i
    exact ((hgraph z.1.1 ⟨(0, t), t.2⟩ (continuousStateClass (z.2 i)) _).mp
      ((continuous_slice_evolution_provider M z.1 0 ⟨t, t.2⟩ (z.2 i) _).mpr rfl)).symm
  rw [hpoint, ← Measure.map_map ha hb, hprod]
  rfl

-- The measurable inverse of the pinned class map recovers the entire forward state law.
private theorem forward_state_class_map_injective {n : ℕ} :
    Function.Injective (Measure.map (fun p : ℝ≥0 → Fin n → AppendixCExtension.State =>
      fun t => continuousTupleClass (p t))) := by
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  let : Nonempty AppendixCExtension.State := by
    refine ⟨expHeightState ⟨⟨fun _ => 0, continuous_const, ?_⟩, rfl⟩⟩
    intro a ha
    simpa only [Real.exp_zero, mul_one, neg_mul] using
      (integrable_exp_neg_mul_sq ha).lintegral_lt_top
  have he := continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
  let c := fun (p : ℝ≥0 → Fin n → AppendixCExtension.State) t => continuousTupleClass (p t)
  let d : (ℝ≥0 → RadonTuple n) → ℝ≥0 → Fin n → AppendixCExtension.State :=
    fun p t i => he.invFun (p t i)
  have hc : Measurable c := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    he.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hd : Measurable d := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    he.measurable_invFun.comp ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hdc : d ∘ c = id := by
    funext p t i
    exact he.leftInverse_invFun (p t i)
  intro μ ν h
  have heq := congrArg (Measure.map d) h
  change Measure.map d (Measure.map c μ) = Measure.map d (Measure.map c ν) at heq
  simpa only [Measure.map_map hd hc, hdc, Measure.map_id] using heq

-- A coordinate readout composes the accepted fixed-time sol map with the tuple projection.
private theorem measurable_common_noise_state_at
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    {n : ℕ} (t : Set.Ici (0 : ℝ)) (i : Fin n) :
    Measurable (fun z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) =>
      AppendixCExtension.sols M 0 t z.1 (z.2 i)) := by
  let solve : AppendixCExtension.Sample M × AppendixCExtension.State → AppendixCExtension.State :=
    fun z => AppendixCExtension.sols M 0 t z.1 z.2
  let coord : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) →
      AppendixCExtension.Sample M × AppendixCExtension.State := fun z => (z.1, z.2 i)
  have hsolve : Measurable solve := ((AppendixCExtension.readouts_measurable_provider M).1 0).2 t
  have hcoord : Measurable coord := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  change Measurable (solve ∘ coord)
  exact hsolve.comp hcoord

-- Assemble the full path measurability from the fixed-time coordinate readouts.
private theorem measurable_common_noise_state_path
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) (n : ℕ) :
    Measurable (fun (z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State))
      (t : ℝ≥0) i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i)) :=
  Measurable.of_eval fun t => Measurable.of_eval fun i => measurable_common_noise_state_at M ⟨t, t.2⟩ i

-- The common-noise continuous solution and the restricted state path have the same class law.
private theorem forward_state_path_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    {n : ℕ} (μ : Measure (ℝ → Fin n → AppendixCExtension.State)) [IsProbabilityMeasure μ]
    (hclass : Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousTupleClass (p t)) μ =
      tuplePathLaw M.probability (μ.map (fun p => continuousTupleClass (p 0))) S) :
    Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State => fun t : ℝ≥0 => p t) μ =
      Measure.map (fun z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) =>
        fun (t : ℝ≥0) i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i))
        ((AppendixCExtension.sampleProbability M).prod (μ.map (fun p => p 0))) := by
  let c := fun (p : ℝ≥0 → Fin n → AppendixCExtension.State) t => continuousTupleClass (p t)
  let u := fun (z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State))
    (t : ℝ≥0) i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i)
  let r := fun (p : ℝ → Fin n → AppendixCExtension.State) (t : ℝ≥0) => p t
  have he : Measurable (continuousTupleClass (n := n)) := Measurable.of_eval fun i =>
    continuous_continuousStateClass.measurable.comp (measurable_pi_apply i)
  have hc : Measurable c := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  have hu : Measurable u := measurable_common_noise_state_path M n
  have hr : Measurable r := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  let ν := μ.map (fun p => p 0)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hνclass : ν.map continuousTupleClass = μ.map (fun p => continuousTupleClass (p 0)) :=
    Measure.map_map he (measurable_pi_apply 0)
  have hcommon : Measure.map (c ∘ u) ((AppendixCExtension.sampleProbability M).prod ν) =
      tuplePathLaw M.probability (ν.map continuousTupleClass) S :=
    common_noise_tuple_class_path_law M S hgraph hmeas ν
  -- Compose the class map with restriction and with the physical solution, then cancel it.
  apply forward_state_class_map_injective
  change Measure.map c (μ.map r) =
    Measure.map c (Measure.map u ((AppendixCExtension.sampleProbability M).prod ν))
  calc
    _ = μ.map (c ∘ r) := Measure.map_map hc hr
    _ = tuplePathLaw M.probability (μ.map (fun p => continuousTupleClass (p 0))) S := hclass
    _ = tuplePathLaw M.probability (ν.map continuousTupleClass) S :=
      congrArg (fun η => tuplePathLaw M.probability η S) hνclass.symm
    _ = Measure.map (c ∘ u) ((AppendixCExtension.sampleProbability M).prod ν) := hcommon.symm
    _ = _ := (Measure.map_map hc hu).symm

-- Exponentiation and logarithms conjugate the common-noise state and height paths
-- in `Sols-n` and `Solk-n`, including their joint initial laws.
private theorem forward_height_path_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    {n : ℕ} (P : Measure HermiteSobolev.HDual) (B : HermiteSobolev.HDual → SignedCocycle)
    (lam : Fin n → ℝ) [IsProbabilityMeasure (busemannTuplePathLaw P B lam)]
    (hstate : Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
        fun t : ℝ≥0 => p t) (busemannTuplePathLaw P B lam) =
      Measure.map (fun z : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) =>
        fun (t : ℝ≥0) i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i))
        ((AppendixCExtension.sampleProbability M).prod
          (Measure.map (fun p => p 0) (busemannTuplePathLaw P B lam)))) :
    Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t)
      (busemannHeightTuplePathLaw P B lam) =
        heightTuplePathLaw M (busemannHeightTupleLaw P B lam 0) := by
  let μ := busemannTuplePathLaw P B lam
  let ν := μ.map (fun p => p 0)
  let e : (Fin n → AppendixCExtension.State) → HeightTuple n :=
    fun f i => logDensityState (f i)
  have hlog := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  have he : Measurable e := Measurable.of_eval fun i => hlog.comp (measurable_pi_apply i)
  let L : (ℝ → Fin n → AppendixCExtension.State) → ℝ → HeightTuple n :=
    fun p t => e (p t)
  have hL : Measurable L := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  -- Apply the time-zero evaluation to the two-sided logarithmic image.
  have hinitial : busemannHeightTupleLaw P B lam 0 = ν.map e := by
    change Measure.map (fun p => p 0) (μ.map L) = (μ.map (fun p => p 0)).map e
    rw [Measure.map_map (measurable_pi_apply 0) hL, Measure.map_map he (measurable_pi_apply 0)]
    rfl
  let l : (ℝ≥0 → Fin n → AppendixCExtension.State) → Set.Ici (0 : ℝ) → HeightTuple n :=
    fun p t => e (p ⟨t, t.2⟩)
  have hl : Measurable l := Measurable.of_eval fun t =>
    he.comp (measurable_pi_apply (⟨t, t.2⟩ : ℝ≥0))
  let R : (ℝ → HeightTuple n) → Set.Ici (0 : ℝ) → HeightTuple n := fun p t => p t
  have hR : Measurable R := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  let r : (ℝ → Fin n → AppendixCExtension.State) → ℝ≥0 → Fin n → AppendixCExtension.State :=
    fun p t => p t
  have hr : Measurable r := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  -- Logarithm commutes with forward restriction, so the state identity applies.
  have hrestrict : Measure.map R (busemannHeightTuplePathLaw P B lam) =
      Measure.map l (μ.map r) := by
    change Measure.map R (μ.map L) = _
    rw [Measure.map_map hR hL, Measure.map_map hl hr]
    rfl
  let u : AppendixCExtension.Sample M × (Fin n → AppendixCExtension.State) →
      ℝ≥0 → Fin n → AppendixCExtension.State :=
    fun z t i => AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 (z.2 i)
  have hu : Measurable u := measurable_common_noise_state_path M n
  let U : AppendixCExtension.Sample M × HeightTuple n → Set.Ici (0 : ℝ) → HeightTuple n :=
    fun z t => heightTupleEvolution M 0 t z.1 z.2
  let E : HeightTuple n → Fin n → AppendixCExtension.State := fun h i => expHeightState (h i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.1.measurable.comp (measurable_pi_apply i)
  have hU : Measurable U := by
    change Measurable ((l ∘ u) ∘ Prod.map id E)
    exact (hl.comp hu).comp (measurable_id.prodMap hE)
  -- The normalized exp/log inverse identifies all heights for the same regular sample.
  have hconj : U ∘ Prod.map id e = l ∘ u := by
    funext z t i
    change logDensityState (AppendixCExtension.sols M 0 t z.1 (expHeightState (logDensityState (z.2 i)))) =
      logDensityState (AppendixCExtension.sols M 0 t z.1 (z.2 i))
    rw [exp_log_homeomorphisms_provider.2.2.2.2.2.1 (z.2 i)]
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  -- Replace only the initial tuple in the product and compose with height evolution.
  have hprod : Measure.map (Prod.map id e) ((AppendixCExtension.sampleProbability M).prod ν) =
      (AppendixCExtension.sampleProbability M).prod (ν.map e) := by
    rw [← Measure.map_prod_map _ _ measurable_id he, Measure.map_id]
  change μ.map r = Measure.map u ((AppendixCExtension.sampleProbability M).prod ν) at hstate
  calc
    _ = Measure.map l (μ.map r) := hrestrict
    _ = Measure.map l (Measure.map u ((AppendixCExtension.sampleProbability M).prod ν)) :=
      congrArg (Measure.map l) hstate
    _ = Measure.map (l ∘ u) ((AppendixCExtension.sampleProbability M).prod ν) :=
      Measure.map_map hl hu
    _ = Measure.map (U ∘ Prod.map id e) ((AppendixCExtension.sampleProbability M).prod ν) :=
      congrArg (fun f => Measure.map f ((AppendixCExtension.sampleProbability M).prod ν)) hconj.symm
    _ = Measure.map U (Measure.map (Prod.map id e) ((AppendixCExtension.sampleProbability M).prod ν)) :=
      (Measure.map_map hU (measurable_id.prodMap he)).symm
    _ = Measure.map U ((AppendixCExtension.sampleProbability M).prod (ν.map e)) :=
      congrArg (Measure.map U) hprod
    _ = heightTuplePathLaw M (busemannHeightTupleLaw P B lam 0) := by
      rw [hinitial]
      rfl

set_option linter.unusedVariables false in
/-- The two-sided Busemann height tuple is stationary and ergodic for every fixed nonzero time
shift. Its forward law is the common-noise KPZ evolution (`thm:KPZinv-n.i`, `Solk-n`).
Assumes `busemann_tuple_initial_stationary_totally_ergodic_provider` from
`KM-PROVE-MAIN-TUPLE-INITIAL` (`Sols-n`). -/
theorem busemann_height_tuple_stationary_totally_ergodic_provider_of_deps
    (h_busemann_tuple_initial_stationary_totally_ergodic_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ),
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
            (busemannTupleClassLaw P.1 B lam 0) S))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannHeightTupleLaw P.1 B lam 0) ∧
    IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannHeightTuplePathLaw P.1 B lam) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      is_invariant_height_tuple_initial M (busemannHeightTupleLaw P.1 B lam 0) ∧
      Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t)
        (busemannHeightTuplePathLaw P.1 B lam) =
          heightTuplePathLaw M (busemannHeightTupleLaw P.1 B lam 0) := by
  -- The equal-sign state law gives the two-sided height law under coordinatewise logarithm.
  obtain ⟨hprob, hdom, hinitial, hheight, hshift, herg⟩ :=
    busemann_height_tuple_two_sided_stationary_totally_ergodic ι P W hW hrecall Z hZ B hB n lam
  let := hprob
  refine ⟨hdom, hinitial, hheight, hshift, herg, ?_⟩
  -- Use the quotient evolution and forward law for the very same noise and Green field.
  obtain ⟨_, _, S, hgraph, hmeas, hclass, _, _⟩ :=
    h_busemann_tuple_initial_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
  obtain ⟨M, hMP, hMW, hMZ⟩ := exists_canonical_she_model_with_supplied_green ι P W hW hrecall Z hZ
  have hgraphM : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q' := by
    rw [hMZ]
    exact hgraph
  have hclassM : Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
      fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
      tuplePathLaw M.probability (busemannTupleClassLaw P.1 B lam 0) S := by
    rw [hMP]
    exact hclass
  -- Recover the joint state law on forward paths and conjugate by the logarithm.
  have hstate := forward_state_path_law M S hgraphM hmeas (busemannTuplePathLaw P.1 B lam) hclassM
  have hforward := forward_height_path_law M P.1 B lam hstate
  refine ⟨M, hMP, hMW, hMZ, ?_, hforward⟩
  -- Stationarity of the two-sided law identifies every forward marginal with time zero.
  intro t
  let R : (ℝ → HeightTuple n) → Set.Ici (0 : ℝ) → HeightTuple n := fun p u => p u
  have hR : Measurable R := Measurable.of_eval fun u => measurable_pi_apply (u : ℝ)
  rw [← hforward, Measure.map_map (measurable_pi_apply t) hR]
  change Measure.map (fun p => p (t : ℝ)) (busemannHeightTuplePathLaw P.1 B lam) =
    Measure.map (fun p => p 0) (busemannHeightTuplePathLaw P.1 B lam)
  calc
    _ = Measure.map (fun p => p 0) (Measure.map (tupleTimeShift (t : ℝ))
        (busemannHeightTuplePathLaw P.1 B lam)) := by
      rw [Measure.map_map (measurable_pi_apply 0) (hshift t).measurable]
      simp only [Function.comp_def, tupleTimeShift, zero_add]
    _ = _ := by rw [(hshift t).map_eq]

/-- The Busemann height tuple has the stationary, totally ergodic path law and
the matching common-noise forward evolution (`thm:KPZinv-n.i`), using the
joint initial tuple provider from `Sols-n`. -/
theorem busemann_height_tuple_stationary_totally_ergodic_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannHeightTupleLaw P.1 B lam 0) ∧
    IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannHeightTuplePathLaw P.1 B lam) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      is_invariant_height_tuple_initial M (busemannHeightTupleLaw P.1 B lam 0) ∧
      Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t)
        (busemannHeightTuplePathLaw P.1 B lam) =
          heightTuplePathLaw M (busemannHeightTupleLaw P.1 B lam 0) := by
  exact busemann_height_tuple_stationary_totally_ergodic_provider_of_deps
    busemann_tuple_initial_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam

end KPZErgodicity

end
