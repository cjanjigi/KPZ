module

public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.CanonicalNoise.Model
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.HeightClassification.HasHeightSlopes
public import KPZErgodicity.Frozen.Main.HeightTuple.BusemannHeightTupleLaw
public import KPZErgodicity.Frozen.Main.HeightTuple.IsErgodicHeightTupleInitial
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClasses
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
public import KPZErgodicity.Main.Provider.MarkovEvolution.HeightEvolutionConjugacy
public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassification
public import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal
open AppendixCExtension (SHEModel Sample State)

private theorem exists_heightTuple_model
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ M : SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z := by
  open HermiteSobolev in
  -- Equip the given canonical noise with the accepted completed temporal action.
  obtain ⟨u, hu, _⟩ := L2Actions.exists_unique
  let U : L2Actions := ⟨u, hu⟩
  obtain ⟨r, hr, _⟩ := TestActions.exists_unique ι U
  let R : TestActions ι U := ⟨r, hr⟩
  obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U R
  have hwhite := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W).mpr hW
  obtain ⟨_, _, _, M, _, _, hP, hnoise, _⟩ :=
    exists_canonical_ergodicity_models_aux ι U R P W G hwhite hrecall hG
  -- Keep the prescribed Green field, whose chaos law survives completion.
  have hZcompleted := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  have hgreen : GreensCDRP.IsNormalizedGreenField M.probability M.noise Z := by
    rw [hP, hnoise]
    exact hZcompleted
  exact ⟨{ M with green := Z, rnField := hgreen }, hP, hnoise, rfl⟩

private noncomputable def heightTupleClass {n : ℕ} (h : HeightTuple n) : RadonTuple n :=
  fun i => heightStateClass (h i)

private theorem measurable_heightTupleClass {n : ℕ} :
    Measurable (heightTupleClass (n := n)) := by
  have hexp : Continuous expHeightState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1
  exact Measurable.of_eval fun i =>
    (continuous_continuousStateClass.comp hexp).measurable.comp (measurable_pi_apply i)

private theorem measurable_heightTupleEvolution {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (n : ℕ) :
    Measurable (fun p : Sample M × HeightTuple n => fun t : Set.Ici (0 : ℝ) =>
      heightTupleEvolution M 0 t p.1 p.2) := by
  -- Each height readout is the measurable SHE readout between exp and log.
  have hexp : Continuous expHeightState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1
  have hlog : Continuous logDensityState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2
  refine Measurable.of_eval fun t => Measurable.of_eval fun i => ?_
  let e : Sample M × HeightTuple n → Sample M × State :=
    fun p => (p.1, expHeightState (p.2 i))
  have he : Measurable e := measurable_fst.prodMk
    (hexp.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  let f : Sample M × State → State := fun p => AppendixCExtension.sols M 0 t p.1 p.2
  have hf : Measurable f := ((AppendixCExtension.readouts_measurable_provider M).1 0).2 t
  change Measurable (logDensityState ∘ f ∘ e)
  exact hlog.measurable.comp (hf.comp he)

private theorem isErgodicTupleInitial_map_heightTupleClass
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    {n : ℕ} (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν]
    (hν : is_ergodic_height_tuple_initial M ν) :
    is_ergodic_tuple_initial M.probability S (ν.map heightTupleClass) := by
  obtain ⟨_, R, hRprob, hshift, hforward, herg⟩ := hν
  let F : (ℝ → HeightTuple n) → (ℝ → RadonTuple n) := fun p t => heightTupleClass (p t)
  have hF : Measurable F :=
    Measurable.of_eval fun t => measurable_heightTupleClass.comp (measurable_pi_apply t)
  refine ⟨R.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hRprob,
    ?_, ?_, herg⟩
  · -- The coordinatewise map commutes with every real time shift.
    intro r
    have hshift_height : Measurable (tupleTimeShift r : (ℝ → HeightTuple n) → _) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    have hshift_radon : Measurable (tupleTimeShift r : (ℝ → RadonTuple n) → _) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    rw [Measure.map_map hshift_radon hF, show tupleTimeShift r ∘ F = F ∘ tupleTimeShift r from rfl,
      ← Measure.map_map hF hshift_height, hshift r]
  · -- Transfer the whole initial tuple together with one regular noise sample.
    let := (AppendixCExtension.sample_probability_provider M).2.1
    let b : Sample M × HeightTuple n → Ω × RadonTuple n := Prod.map Subtype.val heightTupleClass
    have hb : Measurable b := measurable_subtype_coe.prodMap measurable_heightTupleClass
    have hprod : Measure.map b ((AppendixCExtension.sampleProbability M).prod ν) =
        M.probability.prod (ν.map heightTupleClass) := by
      rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_heightTupleClass,
        (AppendixCExtension.sample_probability_provider M).2.2.1]
    let A : Ω × RadonTuple n → (ℝ≥0 → RadonTuple n) :=
      fun p t => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2
    have hA : Measurable A := Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (hmeas ⟨(0, t), t.2⟩).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    let H : Sample M × HeightTuple n → (Set.Ici (0 : ℝ) → HeightTuple n) :=
      fun p t => heightTupleEvolution M 0 t p.1 p.2
    have hH : Measurable H := measurable_heightTupleEvolution M n
    let C : (Set.Ici (0 : ℝ) → HeightTuple n) → (ℝ≥0 → RadonTuple n) :=
      fun p t => heightTupleClass (p ⟨t, t.2⟩)
    have hC : Measurable C := Measurable.of_eval fun t =>
      measurable_heightTupleClass.comp (measurable_pi_apply (⟨t, t.2⟩ : Set.Ici (0 : ℝ)))
    let V : (ℝ → HeightTuple n) → (Set.Ici (0 : ℝ) → HeightTuple n) := fun p t => p t
    have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply t.1
    have hrestrict : Measurable (fun p : ℝ → RadonTuple n => fun t : ℝ≥0 => p t) :=
      Measurable.of_eval fun t => measurable_pi_apply t.1
    -- Apply the scalar conjugacy at every coordinate for this same pair and this same S.
    have hpoint : C ∘ H = A ∘ b := by
      funext p t i
      change continuousStateClass (expHeightState (heightStateEvolution M 0 ⟨t, t.2⟩ p.1 (p.2 i))) =
        S p.1.1 ⟨(0, t), t.2⟩ (continuousStateClass (expHeightState (p.2 i)))
      rw [(height_evolution_conjugacy_provider M 0 ⟨t, t.2⟩ p.1 (p.2 i)).2.1]
      exact ((hgraph p.1.1 ⟨(0, t), t.2⟩ _ _).mp
        ((continuous_slice_evolution_provider M p.1 0 ⟨t, t.2⟩ _ _).mpr rfl)).symm
    -- Restrict the mapped stationary law and compose the two forward readouts.
    rw [Measure.map_map hrestrict hF]
    change Measure.map (C ∘ V) R = Measure.map A _
    rw [← Measure.map_map hC hV, hforward]
    change Measure.map C (Measure.map H _) = Measure.map A _
    rw [Measure.map_map hC hH, hpoint, ← Measure.map_map hA hb, hprod]

private theorem has_height_slopes_of_class_log_slopes (h : HeightState) (am ap : ℝ)
    (hs : has_class_log_slopes (heightStateClass h) am ap) : has_height_slopes h am ap := by
  intro f hf
  -- Use the exponential of this very representative in both logarithmic limits.
  have hright := exp_log_homeomorphisms_provider.2.2.2.2.2.1
  have hclass : continuousStateClass (AppendixCExtension.normalize (expHeightProfile f)) =
      heightStateClass h := by
    change _ = continuousStateClass (expHeightState h)
    rw [← hf]
    exact congrArg continuousStateClass (hright _).symm
  simpa only [expHeightProfile, GreensCDRP.expCKPZ_apply, Real.log_exp] using
    hs.2 (expHeightProfile f) hclass

private theorem map_heightTupleClass_busemannHeightTupleLaw {n : ℕ}
    (P : Measure HermiteSobolev.HDual) (B : HermiteSobolev.HDual → SignedCocycle)
    (lam : Fin n → ℝ) (t : ℝ) :
    (busemannHeightTupleLaw P B lam t).map heightTupleClass = busemannTupleClassLaw P B lam t := by
  have hlog : Continuous logDensityState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2
  have hright := exp_log_homeomorphisms_provider.2.2.2.2.2.1
  have hpath : Measurable (fun (p : ℝ → Fin n → State) u i => logDensityState (p u i)) :=
    Measurable.of_eval fun u => Measurable.of_eval fun i =>
      hlog.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply u))
  -- Cancel exp and log on each coordinate of the common Busemann path.
  rw [busemannHeightTupleLaw, busemannHeightTuplePathLaw,
    Measure.map_map measurable_heightTupleClass (measurable_pi_apply t),
    Measure.map_map (measurable_heightTupleClass.comp (measurable_pi_apply t)) hpath,
    busemannTupleClassLaw]
  refine congrArg (fun f => Measure.map f (busemannTuplePathLaw P B lam)) ?_
  funext p i
  exact congrArg continuousStateClass (hright (p t i))

private theorem heightTupleClass_map_injective (n : ℕ) :
    Function.Injective (Measure.map (heightTupleClass (n := n))) := by
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace State := AppendixCExtension.normalized_profile_polish.1
  have hexp : Continuous expHeightState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1
  have hlog : Continuous logDensityState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2
  have hleft := exp_log_homeomorphisms_provider.2.2.2.2.1
  let E : HeightTuple n → Fin n → State := fun h i => expHeightState (h i)
  let L : (Fin n → State) → HeightTuple n := fun f i => logDensityState (f i)
  have hE : Measurable E := Measurable.of_eval fun i => hexp.measurable.comp (measurable_pi_apply i)
  have hL : Measurable L := Measurable.of_eval fun i => hlog.measurable.comp (measurable_pi_apply i)
  -- The pinned density tuple embeds into the Radon tuple.
  have hc : Continuous (continuousTupleClass (n := n)) :=
    continuous_pi fun i => continuous_continuousStateClass.comp (continuous_apply i)
  have hi : Function.Injective (continuousTupleClass (n := n)) := by
    intro f g h
    exact funext fun i => injective_continuousStateClass (congrFun h i)
  have he := hc.measurableEmbedding hi
  -- Cancel the embedding and then invert the exponential tuple map by log.
  intro μ ν h
  change Measure.map (continuousTupleClass ∘ E) μ = Measure.map (continuousTupleClass ∘ E) ν at h
  rw [← Measure.map_map he.measurable hE, ← Measure.map_map he.measurable hE] at h
  have hlog_law := congrArg (Measure.map L) (he.map_injective h)
  rw [Measure.map_map hL hE, Measure.map_map hL hE,
    show L ∘ E = id from funext fun f => funext fun i => hleft (f i),
    Measure.map_id, Measure.map_id] at hlog_law
  exact hlog_law

set_option linter.unusedVariables false in
/-- `thm:KPZinv-n.ii`, `KPZinv-n.9`: the correlated height tuple has deterministic
one-sided slopes and, under the stated slope condition, the Busemann height law.
This uses `ergodic_tuple_classification_provider` from `KM-PROVE-MAIN-TUPLE-CLASS`. -/
theorem ergodic_height_tuple_classification_provider_of_deps
    (h_ergodic_tuple_classification_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ),
        ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
          (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
            AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
            is_ergodic_tuple_initial
              (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1) S ν →
            (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
            ν (continuousTupleClasses n) = 1 ∧
            ∃ am ap : Fin n → ℝ,
              (∀ i, am i ≤ ap i) ∧
              (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
              ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
                (∀ i, am i = ap i) ∧ ν = busemannTupleClassLaw P.1 B am 0))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
        is_ergodic_height_tuple_initial M ν →
        ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
          (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannHeightTupleLaw P.1 B am 0) := by
  -- Choose the height model on the same completed noise space and Green field.
  obtain ⟨M, hP, hnoise, hgreen⟩ := exists_heightTuple_model ι P W hW hrecall Z hZ
  obtain ⟨S, hgraph, hmeas, hclass⟩ :=
    h_ergodic_tuple_classification_provider ι P W hW hrecall Z hZ B hB n
  have hgraphM : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q' := by
    rw [hgreen]
    exact hgraph
  refine ⟨M, hP, hnoise, hgreen, ?_⟩
  intro ν hν herg
  let := hν
  -- Transport the joint ergodic law into the cemetery-free continuous slice.
  have hergClass := isErgodicTupleInitial_map_heightTupleClass M S hgraphM hmeas ν herg
  rw [hP] at hergClass
  have hprob := (Measure.isProbabilityMeasure_map_iff
    (measurable_heightTupleClass (n := n)).aemeasurable).2 hν
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  have hcemetery (i : Fin n) : (ν.map heightTupleClass) {q | q i = cemeteryClass} = 0 := by
    have hset : MeasurableSet {q : RadonTuple n | q i = cemeteryClass} := by
      change MeasurableSet ((fun q : RadonTuple n => q i) ⁻¹' {cemeteryClass})
      exact (measurableSet_singleton cemeteryClass).preimage (measurable_pi_apply i)
    rw [Measure.map_apply measurable_heightTupleClass hset]
    have hempty : heightTupleClass ⁻¹' {q : RadonTuple n | q i = cemeteryClass} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun h =>
        continuousStateClass_ne_cemeteryClass (expHeightState (h i))
    rw [hempty, measure_empty]
  -- Classify the entire pushed-forward tuple and read off both height slopes.
  obtain ⟨_, am, ap, hle, hslopes, hident⟩ :=
    hclass (ν.map heightTupleClass) hprob hergClass hcemetery
  refine ⟨am, ap, hle, ?_, ?_⟩
  · have hpull := ae_of_ae_map measurable_heightTupleClass.aemeasurable hslopes
    exact hpull.mono fun h hh i => has_height_slopes_of_class_log_slopes (h i) _ _ (hh i)
  · -- Under the printed slope condition, invert the joint Busemann law identity.
    intro hcond
    obtain ⟨heq, hlaw⟩ := hident hcond
    refine ⟨heq, heightTupleClass_map_injective n ?_⟩
    exact hlaw.trans (map_heightTupleClass_busemannHeightTupleLaw P.1 B am 0).symm

/-- The ergodic height tuple classification, `thm:KPZinv-n.ii` and `KPZinv-n.9`. -/
theorem ergodic_height_tuple_classification_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
        is_ergodic_height_tuple_initial M ν →
        ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
          (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannHeightTupleLaw P.1 B am 0) := by
  exact ergodic_height_tuple_classification_provider_of_deps
    ergodic_tuple_classification_provider ι P W hW hrecall Z hZ B hB n


end KPZErgodicity

end
