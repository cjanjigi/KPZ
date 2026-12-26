module

public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuplePathLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsCutProductLaw
import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionMeasurable
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory AppendixCExtension Filter
open scoped Topology ENNReal

-- Restrict to regular samples while retaining the field law and the independent input law.
private theorem sample_green_prod_map {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (M : SHEModel Ω) (ν : Measure B) [IsProbabilityMeasure ν]
    (G : Ω → A) (hG : Measurable G) :
    MeasurePreserving (fun p : Sample M × B => (G p.1.1, p.2))
      ((sampleProbability M).prod ν) ((Measure.map G M.probability).prod ν) := by
  obtain ⟨_, hprob, hmap, _⟩ := sample_probability_provider M
  let := hprob
  have hval : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability := ⟨measurable_subtype_coe, hmap⟩
  have hpush : MeasurePreserving G M.probability (Measure.map G M.probability) := ⟨hG, rfl⟩
  exact MeasurePreserving.prod (hpush.comp hval) (MeasurePreserving.id ν)

private theorem measurable_futureNormalizedGreen :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction => futureNormalizedGreen z 0) := by
  let := GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  let : LocallyCompactSpace (FutureNormalizedGreenDomain 0) :=
    (show IsClosed {q : GreensCDRP.timeOrderedQuadruples | (0 : ℝ) ≤ q.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  exact ContinuousMap.measurable_iff_eval.mpr fun q => ContinuousMap.measurable_eval (q.1, 1)

-- The coordinate specification applies to regular samples in any universe.
private theorem futureGreen_statePath_eq_sols {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (F : C(FutureNormalizedGreenDomain 0, ℝ) × State → (Set.Ici (0 : ℝ) → State))
    (hzero : ∀ z f, F (z, f) ⟨0, le_rfl⟩ = f)
    (hratio : ∀ z f (t : Set.Ioi (0 : ℝ)) (g : State),
      (∀ q : ℚ, (futureGreenSuperposition z f t.1 q t.2).toReal /
        (futureGreenSuperposition z f t.1 0 t.2).toReal = g.1.1 q) →
      F (z, f) ⟨t.1, t.2.le⟩ = g)
    (ω : Sample M) (f : State) :
    F (futureNormalizedGreen (M.green ω.1) 0, f) = fun t => sols M 0 t ω f := by
  funext t
  rcases t.2.eq_or_lt with ht | ht
  · have ht0 : t = ⟨0, le_rfl⟩ := Subtype.ext ht.symm
    subst t
    rw [hzero, sols_initial]
  · exact hratio _ _ ⟨t.1, ht⟩ _ fun q => (sols_futureGreen_ratio M ω f t.1 q ht).symm

-- Use the constant unit state as the reference for the measurable readout.
private theorem nonempty_state : Nonempty State := by
  obtain ⟨u, _⟩ := KPZInvariance.exists_one_cicmSlice_provider
  exact ⟨u⟩

-- Read every height coordinate from the same future field and initial tuple.
private theorem height_tuple_path_law_readout {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν]
    (F : C(FutureNormalizedGreenDomain 0, ℝ) × State → (Set.Ici (0 : ℝ) → State))
    (hF : Measurable F)
    (hmodel : ∀ (ω : Sample M) (f : State),
      F (futureNormalizedGreen (M.green ω.1) 0, f) = fun t => sols M 0 t ω f) :
    heightTuplePathLaw M ν =
      Measure.map (fun p : C(FutureNormalizedGreenDomain 0, ℝ) × HeightTuple n =>
        fun t i => logDensityState (F (p.1, expHeightState (p.2 i)) t))
        ((Measure.map (fun ω => futureNormalizedGreen (M.green ω) 0) M.probability).prod ν) := by
  -- Exponentiate each initial height and take the logarithm of its evolved state.
  let H : C(FutureNormalizedGreenDomain 0, ℝ) × HeightTuple n →
      Set.Ici (0 : ℝ) → HeightTuple n :=
    fun p t i => logDensityState (F (p.1, expHeightState (p.2 i)) t)
  have hH : Measurable H := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable.comp
      ((measurable_pi_apply t).comp (hF.comp (measurable_fst.prodMk
        (exp_log_homeomorphisms_provider.2.2.2.2.2.2.1.measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)))))
  let G := fun ω => futureNormalizedGreen (M.green ω) 0
  have hp := sample_green_prod_map M ν G (measurable_futureNormalizedGreen.comp M.rnField.1)
  have heq : (fun p : Sample M × HeightTuple n => fun t => heightTupleEvolution M 0 t p.1 p.2) =
      H ∘ (fun p : Sample M × HeightTuple n => (G p.1.1, p.2)) := by
    funext p t i
    exact congrArg logDensityState (congrFun (hmodel p.1 (expHeightState (p.2 i))) t).symm
  rw [heightTuplePathLaw, heq, ← Measure.map_map hH hp.measurable, hp.map_eq]

/-- The joint forward KPZ path law of `Solk-n` is common to both realizations. -/
theorem height_tuple_path_law_eq_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : SHEModel Ω) (M' : SHEModel Ω') {n : ℕ}
    (ν : Measure (HeightTuple n)) [IsProbabilityMeasure ν] :
    heightTuplePathLaw M ν = heightTuplePathLaw M' ν := by
  obtain ⟨f₀⟩ := nonempty_state
  obtain ⟨F, hF, _, hzero, hratio⟩ := exists_futureGreen_statePath_readout.{0} f₀
  -- Apply the same tuple readout to the common future-field law and the same initial tuple.
  let := M.isProbability
  let := M'.isProbability
  have hgreen := future_normalized_green_identDistrib M.probability M'.probability
    M.noise M'.noise M.whiteNoise M'.whiteNoise M.green M'.green M.rnField M'.rnField 0
  rw [height_tuple_path_law_readout M ν F hF (futureGreen_statePath_eq_sols M F hzero hratio),
    height_tuple_path_law_readout M' ν F hF (futureGreen_statePath_eq_sols M' F hzero hratio)]
  rw [hgreen.map_eq]

-- Compare the scalar laws using the same future-state readout for both models.
private theorem forward_state_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (M : SHEModel Ω) (M' : SHEModel Ω')
    (hZ : IdentDistrib M.green M'.green M.probability M'.probability)
    (μ : ProbabilityMeasure State) :
    forwardStateLaw M μ = forwardStateLaw M' μ := by
  obtain ⟨f₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure State)
  obtain ⟨F, hF, _, hzero, hratio⟩ := exists_futureGreen_statePath_readout.{0} f₀
  have hleft := futureGreen_readout_forwardStateLaw M μ F hF
    (futureGreen_statePath_eq_sols M F hzero hratio)
  have hright := futureGreen_readout_forwardStateLaw M' μ F hF
    (futureGreen_statePath_eq_sols M' F hzero hratio)
  have hfuture := (hZ.comp measurable_futureNormalizedGreen).map_eq
  rw [← hleft, ← hright]
  simp only [Function.comp_def] at hfuture
  rw [hfuture]

-- The map of a forward path by time evaluation recovers the evolved state marginal.
private theorem forward_state_law_eval {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (P : Measure State) (t : Set.Ici (0 : ℝ)) :
    Measure.map (fun p => p t) (forwardStateLaw M P) =
      Measure.map (fun z : Sample M × State => sols M 0 t z.1 z.2)
        ((sampleProbability M).prod P) := by
  have hmeas : Measurable (fun z : Sample M × State => fun u : Set.Ici (0 : ℝ) =>
      sols M 0 u z.1 z.2) := Measurable.of_eval fun u => ((readouts_measurable_provider M).1 0).2 u
  exact Measure.map_map (measurable_pi_apply t) hmeas

-- The cut law retains the physical Green restriction and the log-ratio on the same sample.
private theorem pS_eq_of_green_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (M : SHEModel Ω) (M' : SHEModel Ω')
    (hZ : IdentDistrib M.green M'.green M.probability M'.probability)
    (μ : ProbabilityMeasure State) (S : ℝ) :
    pS M μ S = pS M' μ S := by
  let V : GreensCDRP.NormalizedGreenFunction × State → Set.Ici S → ℝ → ℝ≥0∞ :=
    fun p t x => if h : S < t.1 then
      GreensCDRP.superposition p.1 1 S t.1 x h (density p.2.1)
      else ENNReal.ofReal (p.2.1.1 x)
  have hV (t : Set.Ici S) (x : ℝ) : Measurable (fun p => V p t x) := by
    by_cases ht : S < t.1
    · have hprofile : Measurable stateContinuousProfile :=
        (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable.comp
          continuous_subtype_val.measurable
      have hm := GreensCDRP.measurable_superposition_withDensity
        (fun p : GreensCDRP.NormalizedGreenFunction × State => p.1) measurable_fst
        (stateContinuousProfile ∘ Prod.snd) (hprofile.comp measurable_snd) 1 S
      have he := hm.comp (measurable_id.prodMk
        (measurable_const.prodMk measurable_const) :
        Measurable (fun p : GreensCDRP.NormalizedGreenFunction × State =>
          (p, (⟨t.1, ht⟩ : Set.Ioi S), x)))
      rw [show (fun p => V p t x) = (fun p =>
        GreensCDRP.superposition p.1 1 S t.1 x ht (density p.2.1)) from
          funext fun _ => dite_eq_left ht]
      exact he
    · have hvalue : Measurable (fun f : State => f.1.1 x) :=
        (continuous_profile_value.comp (continuous_subtype_val.prodMk continuous_const)).measurable
      rw [show (fun p => V p t x) = (fun p => ENNReal.ofReal (p.2.1.1 x)) from
        funext fun _ => dite_eq_right ht]
      exact (hvalue.comp measurable_snd).ennreal_ofReal
  let restrict : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → C(US S, ℝ) :=
    fun g => g.comp ⟨fun q => ⟨q.1, q.2.2⟩, by fun_prop⟩
  -- Use evaluation coordinates for the cocycle, which is continuous on regular samples.
  let e : GammaS S → C(US S, ℝ) × (RS S → ℝ) := fun p => (p.1, p.2)
  have he : Measurable e := measurable_fst.prodMk
    (Measurable.of_eval fun q => (ContinuousMap.measurable_eval q).comp measurable_snd)
  let J : GreensCDRP.NormalizedGreenFunction × State → C(US S, ℝ) × (RS S → ℝ) :=
    fun p => (restrict (GreensCDRP.sheGreen p.1 1),
      fun q => Real.log (V p ⟨q.1.2.2.1, q.2.2⟩ q.1.2.2.2).toReal -
        Real.log (V p ⟨q.1.1, q.2.1⟩ q.1.2.1).toReal)
  have hJ : Measurable J :=
    ((ContinuousMap.continuous_precomp _).measurable.comp
      (measurable_physicalGreen.comp measurable_fst)).prodMk
      (Measurable.of_eval fun q => ((hV _ _).ennreal_toReal.log).sub ((hV _ _).ennreal_toReal.log))
  have hmaps : Measure.map e (pS M μ S) = Measure.map e (pS M' μ S) := by
    have hp := sample_green_prod_map M (μ : Measure State) M.green M.rnField.1
    have hp' := sample_green_prod_map M' (μ : Measure State) M'.green M'.rnField.1
    calc
      _ = Measure.map J ((Measure.map M.green M.probability).prod μ) := by
        rw [pS, Measure.map_map he ((readouts_measurable_provider M).1 S).1,
          ← hp.map_eq, Measure.map_map hJ hp.measurable]
        rfl
      _ = Measure.map J ((Measure.map M'.green M'.probability).prod μ) := by rw [hZ.map_eq]
      _ = _ := by
        rw [pS, Measure.map_map he ((readouts_measurable_provider M').1 S).1,
          ← hp'.map_eq, Measure.map_map hJ hp'.measurable]
        rfl
  -- The Green component and all cocycle evaluations generate the cut σ-algebra.
  have heg : @Measurable _ _ (MeasurableSpace.comap e inferInstance) inferInstance
      (id : GammaS S → GammaS S) := by
    have h : Measurable[MeasurableSpace.comap e inferInstance] e := comap_measurable e
    apply Measurable.prod
    · exact h.fst
    · let : MeasurableSpace (GammaS S) := MeasurableSpace.comap e inferInstance
      exact ContinuousMap.measurable_iff_eval.mpr fun q => (measurable_pi_apply q).comp h.snd
  have hle : (inferInstance : MeasurableSpace (GammaS S)) ≤ MeasurableSpace.comap e inferInstance := by
    simpa only [MeasurableSpace.comap_id] using heg.comap_le
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hle A hA
  rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hmaps]

/-- The stationary scalar path, its extension restrictions and the product
laws at each cut in `bb409` are preserved for the same initial and extension laws. -/
theorem scalar_model_law_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (M : SHEModel Ω) (M' : SHEModel Ω')
    (hZ : IdentDistrib M.green M'.green M.probability M'.probability)
    (μ : ProbabilityMeasure State) (η : ProbabilityMeasure Gamma) :
    (is_ergodic_initial M μ ↔ is_ergodic_initial M' μ) ∧
    (IsExtension M μ η ↔ IsExtension M' μ η) ∧
    (IsCutProductLaw M μ η ↔ IsCutProductLaw M' μ η) := by
  have hpath := forward_state_law_eq M M' hZ μ
  have hinv : is_invariant_initial M μ ↔ is_invariant_initial M' μ := by
    simp only [is_invariant_initial, ← forward_state_law_eval, hpath]
  have hcut (r : ℝ) :
      Measure.map (fun ω => tupleFutureGreen (M.green ω) r) M.probability =
        Measure.map (fun ω => tupleFutureGreen (M'.green ω) r) M'.probability := by
    -- Restrict the common strict-time physical Green law to the future of this cut.
    have hm : Measurable (fun z => tupleFutureGreen z r) :=
      (ContinuousMap.continuous_precomp _).measurable.comp measurable_physicalGreen
    exact (hZ.comp hm).map_eq
  refine ⟨?_, ?_, ?_⟩
  · -- Preserve the stationary two-sided witness and its ergodicity.
    simp only [is_ergodic_initial, hinv, hpath]
  · -- Preserve the extension measure at every prescribed future restriction.
    simp only [IsExtension, pS_eq_of_green_law M M' hZ μ]
  · -- Preserve the independent cut product with the same initial profile law.
    simp only [IsCutProductLaw, hcut]

end KPZErgodicity.RealizationTransfer.Proofs
