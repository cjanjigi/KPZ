module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerMeshDensity
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
public import GreensCDRP.Chaos.Law.Covariance
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Mild.SuperpositionMeasurable
public import PathLaws.Measure.FiniteEvaluationExt
public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import GreensCDRP.Topology.CICM.Coordinates
public import GreensCDRP.MeasureTheory.ContinuousMapEvaluation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter AppendixCExtension
open scoped Topology ENNReal

namespace SpeedEndpointReflection

/-- Reflect the Green and cocycle coordinates in the spatial variables for `bb556`. -/
def reflectEnv (γ : AppendixCExtension.Gamma) : AppendixCExtension.Gamma :=
  (γ.1.comp ⟨fun q => ⟨(q.1.1, -q.1.2.1, q.1.2.2.1, -q.1.2.2.2), q.2⟩,
    by fun_prop⟩,
   γ.2.comp ⟨fun q => (q.1, -q.2.1, q.2.2.1, -q.2.2.2), by fun_prop⟩)

private theorem reflect_mesh (γ : AppendixCExtension.Gamma) (t y : ℝ) (n : ℕ)
    (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) (u : Fin n → ℝ) :
    genericPolymerMeshDensity (reflectEnv γ) t y n τ hτ u =
      genericPolymerMeshDensity γ t (-y) n τ hτ (-u) := by
  have hsnoc : Fin.snoc (α := fun _ => ℝ) (-u) (-y) = -Fin.snoc (α := fun _ => ℝ) u y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  unfold genericPolymerMeshDensity
  simp only [hsnoc, Pi.neg_apply]
  rfl

private theorem map_neg_withDensity {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) :
    Measure.map (fun u => -u) (volume.withDensity f) =
      volume.withDensity (fun u => f (-u)) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    ⟨⟨fun u => -u, fun u => -u, neg_neg, neg_neg⟩, measurable_neg, measurable_neg⟩
  have hp : MeasurePreserving e volume volume :=
    volume_preserving_pi (fun _ => Measure.measurePreserving_neg (volume : Measure ℝ))
  ext S hS
  rw [Measure.map_apply (f := fun u : Fin n → ℝ => -u) measurable_neg hS,
    withDensity_apply _ (hS.preimage measurable_neg), withDensity_apply _ hS]
  rw [← lintegral_indicator (hS.preimage measurable_neg), ← lintegral_indicator hS]
  trans ∫⁻ u, (S.indicator fun v => f (-v)) (e u) ∂volume
  swap
  · exact (hp.lintegral_map_equiv _).symm
  apply lintegral_congr
  intro u
  change ((fun v : Fin n → ℝ => -v) ⁻¹' S).indicator f u =
    (S.indicator fun v => f (-v)) (-u)
  by_cases hu : -u ∈ S
  · simp [Set.indicator, hu]
  · simp [Set.indicator, hu]

/-- Reflect the polymer paths and the spatial root together for `bb556`. -/
noncomputable def reflectFamily (Q : GenericPolymerFamily) : GenericPolymerFamily :=
  fun t y => (Q t (-y)).map (fun X => -X)

/-- Reflection preserves the polymer specification `NEBus245` with the reflected environment and root. -/
theorem reflect_family (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) :
    is_generic_polymer_family (reflectEnv γ)
      (reflectFamily Q) := by
  intro t y
  unfold reflectFamily
  have ha : Measurable (fun X : BackwardPolymerPath t => -X) :=
    measurable_neg
  refine ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff ha.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    filter_upwards [(hQ t (-y)).1] with X hX
    change -X ⟨t, _⟩ = y
    rw [hX, neg_neg]
  · intro n τ hτ hend
    let A (X : BackwardPolymerPath t) (i : Fin n) := X (τ i.castSucc)
    have hA : Measurable A := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hA ha]
    change Measure.map ((fun u : Fin n → ℝ => -u) ∘ A) (Q t (-y)).toMeasure = _
    rw [← Measure.map_map measurable_neg hA]
    change Measure.map (fun u : Fin n → ℝ => -u) (Measure.map _ (Q t (-y)).toMeasure) = _
    rw [(hQ t (-y)).2 n τ hτ hend, map_neg_withDensity]
    simp only [reflect_mesh]

private def reflectNormalized (z : GreensCDRP.NormalizedGreenFunction) :
    GreensCDRP.NormalizedGreenFunction :=
  z.comp ⟨fun q => (⟨(q.1.1.1, -q.1.1.2.1, q.1.1.2.2.1, -q.1.1.2.2.2), q.1.2⟩, q.2),
    by fun_prop⟩

-- Space reflection of the finite chaos vectors determines the whole normalized Green law.

private theorem reflected_normalized_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    IdentDistrib (fun ω => reflectNormalized (M.green ω)) M.green M.probability M.probability := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  obtain ⟨hm, I, hI, hpt⟩ := M.rnField
  have hmr : Measurable (fun ω => reflectNormalized (M.green ω)) :=
    (ContinuousMap.continuous_precomp _).measurable.comp hm
  apply PathLaws.identDistrib_continuous_of_fin_eval hmr.aemeasurable hm.aemeasurable
  intro n q
  let s (i : Fin n) := (q i).1.1.1
  let y (i : Fin n) := (q i).1.1.2.1
  let t (i : Fin n) := (q i).1.1.2.2.1
  let x (i : Fin n) := (q i).1.1.2.2.2
  let β (i : Fin n) := (q i).2
  let τ (i : Fin n) := if s i < t i then t i else s i + 1
  have hτ (i : Fin n) : s i < τ i := by
    dsimp only [τ]
    split_ifs with h
    · exact h
    · linarith
  choose V hV hZV using fun i => (hpt (s i) (y i) (τ i) (x i) (β i) (hτ i).le).1 (hτ i)
  choose V' hV' hZV' using fun i =>
    (hpt (s i) (-y i) (τ i) (-x i) (β i) (hτ i).le).1 (hτ i)
  have hlaw := (GreensCDRP.normalized_chaos_spaceReflection_joint_identDistrib
    M.probability M.noise I n s y τ x β V V' M.whiteNoise (fun k _ => hI k) hτ hV hV').1
  let mask (a : Fin n → ℝ) (i : Fin n) := if s i < t i then a i else 1
  have hmask : Measurable mask := measurable_pi_iff.mpr fun i => by
    dsimp only [mask]
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  have hl : (fun ω i => reflectNormalized (M.green ω) (q i)) =ᵐ[M.probability]
      fun ω => mask (fun i => 1 + V' i ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.mpr
    intro i
    have hst : s i ≤ t i := (q i).1.2
    by_cases h : s i < t i
    · filter_upwards [hZV' i] with ω hω
      simpa only [τ, mask, h, ite_true, reflectNormalized, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] using hω
    · filter_upwards [(hpt (s i) (-y i) (t i) (-x i) (β i) hst).2.1
        (le_antisymm hst (le_of_not_gt h))] with ω hω
      simpa only [mask, h, ite_false, reflectNormalized, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] using hω
  have hr : (fun ω i => M.green ω (q i)) =ᵐ[M.probability]
      fun ω => mask (fun i => 1 + V i ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.mpr
    intro i
    have hst : s i ≤ t i := (q i).1.2
    by_cases h : s i < t i
    · filter_upwards [hZV i] with ω hω
      simpa only [τ, mask, h, ite_true] using hω
    · filter_upwards [(hpt (s i) (y i) (t i) (x i) (β i) hst).2.1
        (le_antisymm hst (le_of_not_gt h))] with ω hω
      simpa only [mask, h, ite_false] using hω
  exact (IdentDistrib.of_ae_eq
    (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (q i)).comp hmr).aemeasurable
    hl).trans ((hlaw.comp hmask).trans (IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (q i)).comp hm).aemeasurable
      hr).symm)

private def realNegation : ℝ ≃ᵐ ℝ :=
  ⟨⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩, measurable_neg, measurable_neg⟩

private theorem realNegation_preserves_volume : MeasurePreserving realNegation volume volume :=
  Measure.measurePreserving_neg volume

/-- Reflect the normalized initial profile in the spatial variable for `bb556`. -/
def reflectState (f : State) : State :=
  ⟨⟨fun x => f.1.1 (-x), f.1.2.1.comp continuous_neg, fun x => f.1.2.2.1 (-x),
    fun a ha => by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f.1.1 x) := by
          calc
            _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * (-x) ^ 2)) * f.1.1 (-x)) := by
              apply lintegral_congr
              intro x
              rw [neg_sq]
            _ = _ := (realNegation_preserves_volume.lintegral_map_equiv
              (fun x => ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f.1.1 x)) realNegation).symm
        _ < ∞ := f.1.2.2.2 a ha⟩, by simp [f.2]⟩

private theorem measurable_reflectState : Measurable reflectState := by
  apply (measurable_state_iff _).mpr
  intro q
  change Measurable (fun f : State => f.1.1 (-(q : ℝ)))
  simpa only [id_eq, Rat.cast_neg] using
    ((measurable_state_iff (id : State → State)).mp measurable_id (-q))

private theorem reflectState_involution : Function.Involutive reflectState := by
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.1.1 (- -x) = f.1.1 x
  rw [neg_neg]

private def reflectWindow (S : ℝ) (g : GammaS S) : GammaS S :=
  (g.1.comp ⟨fun q => ⟨(q.1.1, -q.1.2.1, q.1.2.2.1, -q.1.2.2.2), q.2⟩, by fun_prop⟩,
    g.2.comp ⟨fun q => ⟨(q.1.1, -q.1.2.1, q.1.2.2.1, -q.1.2.2.2), q.2⟩, by fun_prop⟩)

/-- The reflected Green and cocycle readouts in `bb556` are measurable. -/
theorem measurable_reflectEnv : Measurable reflectEnv :=
  (((ContinuousMap.continuous_precomp _).comp continuous_fst).prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)).measurable

private theorem measurable_reflectWindow (S : ℝ) : Measurable (reflectWindow S) :=
  (((ContinuousMap.continuous_precomp _).comp continuous_fst).prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)).measurable

private theorem reflect_restrict (S : ℝ) :
    restrictS S ∘ reflectEnv = reflectWindow S ∘ restrictS S := by
  funext γ
  rfl

private noncomputable def solutionEvaluation (z : GreensCDRP.NormalizedGreenFunction)
    (f : State) (S : ℝ) (t : Set.Ici S) (x : ℝ) : ℝ≥0∞ :=
  if h : S < t.1 then GreensCDRP.superposition z 1 S t.1 x h (density f.1)
  else ENNReal.ofReal (f.1.1 x)

private theorem measurable_solutionEvaluation (S : ℝ) (t : Set.Ici S) (x : ℝ) :
    Measurable (fun p : GreensCDRP.NormalizedGreenFunction × State =>
      solutionEvaluation p.1 p.2 S t x) := by
  by_cases ht : S < t.1
  · let repr (f : State) : C(ℝ, ℝ) := ⟨f.1.1, f.1.2.1⟩
    have hrepr : Measurable repr :=
      (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable.comp
        continuous_subtype_val.measurable
    have hm := GreensCDRP.measurable_superposition_withDensity
      (fun p : GreensCDRP.NormalizedGreenFunction × State => p.1) measurable_fst
      (fun p => repr p.2) (hrepr.comp measurable_snd) 1 S
    let B := GreensCDRP.NormalizedGreenFunction × State
    let atTime (p : B) : B × Set.Ioi S × ℝ := (p, ⟨t.1, ht⟩, x)
    have ha : Measurable atTime := measurable_id.prodMk measurable_const
    have h := hm.comp ha
    change Measurable (fun p : B => GreensCDRP.superposition p.1 1 S t.1 x ht (density p.2.1)) at h
    simpa only [solutionEvaluation, ht, dite_true] using h
  · simp only [solutionEvaluation, ht, dite_false]
    have hm : Measurable (fun p : GreensCDRP.NormalizedGreenFunction × State => (p.2.1, x)) :=
      ((continuous_subtype_val.measurable : Measurable (fun f : State => f.1)).comp
        measurable_snd).prodMk measurable_const
    exact (continuous_profile_value_provider.measurable.comp hm).ennreal_ofReal

-- The one spatial substitution acts on both the starting profile and the terminal point.

private theorem reflect_solutionEvaluation (z : GreensCDRP.NormalizedGreenFunction)
    (f : State) (S : ℝ) (t : Set.Ici S) (x : ℝ) :
    solutionEvaluation (reflectNormalized z) f S t x =
      solutionEvaluation z (reflectState f) S t (-x) := by
  by_cases ht : S < t.1
  · rw [solutionEvaluation, solutionEvaluation, dite_eq_left ht, dite_eq_left ht]
    change (∫⁻ y, ENNReal.ofReal (GreensCDRP.heat (t.1 - S) (x - y) *
        z (⟨(S,-y,t.1,-x),ht.le⟩, 1))
        ∂volume.withDensity (fun y => ENNReal.ofReal (f.1.1 y))) =
      ∫⁻ y, ENNReal.ofReal (GreensCDRP.heat (t.1 - S) (-x - y) *
        z (⟨(S,y,t.1,-x),ht.le⟩, 1))
        ∂volume.withDensity (fun y => ENNReal.ofReal (f.1.1 (-y)))
    have hfm : Measurable (fun y => ENNReal.ofReal (f.1.1 (-y))) :=
      (f.1.2.1.measurable.comp measurable_neg).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume f.1.2.1.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      lintegral_withDensity_eq_lintegral_mul_non_measurable volume hfm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (f.1.1 (-(-y))) *
          ENNReal.ofReal (GreensCDRP.heat (t.1 - S) (-x - (-y)) *
            z (⟨(S,-y,t.1,-x),ht.le⟩,1)) := by
        apply lintegral_congr
        intro y
        rw [neg_neg, show -x - -y = y - x by ring, GreensCDRP.heat_sub_comm]
        rfl
      _ = _ := (realNegation_preserves_volume.lintegral_map_equiv
        (fun y => ENNReal.ofReal (f.1.1 (-y)) *
          ENNReal.ofReal (GreensCDRP.heat (t.1 - S) (-x - y) *
            z (⟨(S,y,t.1,-x),ht.le⟩,1))) realNegation).symm
  · simp only [solutionEvaluation, ht, dite_false, reflectState, neg_neg]

private theorem reflect_greenEvaluation (z : GreensCDRP.NormalizedGreenFunction)
    (s x t y : ℝ) (hst : s < t) :
    GreensCDRP.greenFunction (reflectNormalized z) 1 s x t y hst =
      GreensCDRP.greenFunction z 1 s (-x) t (-y) hst := by
  change GreensCDRP.heat (t - s) (y - x) * _ =
    GreensCDRP.heat (t - s) (-y - -x) * _
  rw [show -y - -x = x - y by ring, GreensCDRP.heat_sub_comm _ y x]
  rfl

-- The regular-sample product pushes forward to the original full Green law and
-- the independent initial state, including when the latter law is reflected.

private theorem sample_green_product {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] :
    Measure.map (fun p : Sample M × State => (M.green p.1.1, p.2))
      ((sampleProbability M).prod P) = (Measure.map M.green M.probability).prod P := by
  let : IsProbabilityMeasure (sampleProbability M) := (sample_probability_provider M).2.1
  change Measure.map (Prod.map (M.green ∘ Subtype.val) id) _ = _
  rw [← Measure.map_prod_map _ _ (M.rnField.1.comp measurable_subtype_coe) measurable_id,
    ← Measure.map_map M.rnField.1 measurable_subtype_coe, (sample_probability_provider M).2.2.1,
    Measure.map_id]

-- Both coordinates of the restricted pair use the same reflected Green sample.

private theorem reflected_restart_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (S : ℝ) :
    Measure.map (reflectWindow S) (pS M P S) = pS M (Measure.map reflectState P) S := by
  let : PolishSpace (GammaS S) := polishSpace_gammaS S
  let : IsProbabilityMeasure (Measure.map reflectState P) :=
    inferInstance
  let : IsProbabilityMeasure (sampleProbability M) := (sample_probability_provider M).2.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (US S)
  obtain ⟨R, hRc, hR⟩ := TopologicalSpace.exists_countable_dense (RS S)
  let : Countable D := hDc.to_subtype
  let : Countable R := hRc.to_subtype
  let E (γ : GammaS S) := ((fun q : D => γ.1 q.1), (fun q : R => γ.2 q.1))
  have hEc : Continuous E :=
    (continuous_pi fun q : D => (continuous_eval_const q.1).comp continuous_fst).prodMk
      (continuous_pi fun q : R => (continuous_eval_const q.1).comp continuous_snd)
  have hEi : Function.Injective E := by
    intro γ γ' h
    apply Prod.ext
    · apply ContinuousMap.ext
      intro x
      exact (closure_minimal (fun q hq => congrFun (congrArg Prod.fst h) ⟨q,hq⟩)
        (isClosed_eq γ.1.continuous γ'.1.continuous)) (hD x)
    · apply ContinuousMap.ext
      intro x
      exact (closure_minimal (fun q hq => congrFun (congrArg Prod.snd h) ⟨q,hq⟩)
        (isClosed_eq γ.2.continuous γ'.2.continuous)) (hR x)
  let read (p : GreensCDRP.NormalizedGreenFunction × State) :=
    ((fun q : D => GreensCDRP.greenFunction p.1 1 q.1.1.1 q.1.1.2.1
      q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.2),
     fun q : R => Real.log (solutionEvaluation p.1 p.2 S ⟨q.1.1.2.2.1, q.1.2.2⟩
      q.1.1.2.2.2).toReal -
        Real.log (solutionEvaluation p.1 p.2 S ⟨q.1.1.1, q.1.2.1⟩ q.1.1.2.1).toReal)
  have hread : Measurable read := by
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro q
      let pt : ↥GreensCDRP.timeOrderedQuadruples × ℝ := (⟨q.1.1,q.1.2.2.le⟩, 1)
      exact ((ContinuousMap.measurable_eval (Y := ℝ) pt).comp measurable_fst).const_mul _
    · exact measurable_pi_iff.mpr fun q =>
        ((measurable_solutionEvaluation S ⟨q.1.1.2.2.1, q.1.2.2⟩ _).ennreal_toReal.log).sub
          (measurable_solutionEvaluation S ⟨q.1.1.1, q.1.2.1⟩ _).ennreal_toReal.log
  let A (p : Sample M × State) := (M.green p.1.1, p.2)
  have hA : Measurable A := (M.rnField.1.comp measurable_fst.subtype_coe).prodMk measurable_snd
  let T := Prod.map reflectNormalized reflectState
  have hT : Measurable T :=
    (ContinuousMap.continuous_precomp _).measurable.prodMap measurable_reflectState
  have hRleft : (E ∘ reflectWindow S) ∘ jointS M S = (read ∘ T) ∘ A := by
    funext p
    apply Prod.ext
    · funext q
      exact (reflect_greenEvaluation (M.green p.1.1) _ _ _ _ q.1.2.2).symm
    · funext q
      change Real.log (solutionEvaluation (M.green p.1.1) p.2 S ⟨q.1.1.2.2.1, q.1.2.2⟩
          (-q.1.1.2.2.2)).toReal -
        Real.log (solutionEvaluation (M.green p.1.1) p.2 S ⟨q.1.1.1, q.1.2.1⟩
          (-q.1.1.2.1)).toReal = _
      dsimp only [read, T, Function.comp_def, A, Prod.map]
      rw [reflect_solutionEvaluation, reflect_solutionEvaluation, reflectState_involution p.2]
  apply (hEc.measurableEmbedding hEi).map_injective
  rw [Measure.map_map hEc.measurable (measurable_reflectWindow S)]
  unfold pS
  rw [Measure.map_map (hEc.measurable.comp (measurable_reflectWindow S))
      ((readouts_measurable_provider M).1 S).1,
    Measure.map_map hEc.measurable ((readouts_measurable_provider M).1 S).1, hRleft]
  change Measure.map ((read ∘ T) ∘ A) _ = Measure.map (read ∘ A) _
  rw [← Measure.map_map (hread.comp hT) hA, ← Measure.map_map hread hA,
    sample_green_product M P, sample_green_product M (Measure.map reflectState P),
    ← Measure.map_map hread hT]
  have hmap : Measure.map T ((Measure.map M.green M.probability).prod P) =
      (Measure.map M.green M.probability).prod (Measure.map reflectState P) := by
    have hm : Measurable reflectNormalized := (ContinuousMap.continuous_precomp _).measurable
    rw [← Measure.map_prod_map _ _ hm measurable_reflectState, Measure.map_map hm M.rnField.1]
    change (Measure.map (fun ω => reflectNormalized (M.green ω)) M.probability).prod _ = _
    rw [(reflected_normalized_law M).map_eq]
  rw [hmap]

/-- Reflecting both coordinates of the law in `pr:bfP3` gives the extension for the reflected initial law. -/
theorem reflected_extension {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (ν : Measure Gamma) (hν : IsExtension M P ν) :
    IsExtension M (Measure.map reflectState P) (Measure.map reflectEnv ν) := by
  let : IsProbabilityMeasure ν := hν.1
  refine ⟨inferInstance, fun S => ?_⟩
  rw [Measure.map_map (continuous_restrictS S).measurable measurable_reflectEnv,
    reflect_restrict, ← Measure.map_map (measurable_reflectWindow S)
      (continuous_restrictS S).measurable, hν.2 S, reflected_restart_law]

private theorem cocycle_state_evaluation {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (ω : Sample M) (f : State) (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    Real.exp (bS M 0 ω f ⟨(0,0,t.1,x), le_rfl, t.2⟩ -
      bS M 0 ω f ⟨(0,0,t.1,0), le_rfl, t.2⟩) = (sols M 0 t ω f).1.1 x := by
  let mass (t : Set.Ici (0 : ℝ)) (x : ℝ) := (physicalSolution M 0 t ω.1 f.1 x).toReal
  have hp (x : ℝ) : 0 < mass t x := ((ω.2 0 f.1).valid t).2.2.1 x
  change Real.exp ((Real.log (mass t x) - Real.log (mass ⟨0, Set.mem_Ici.mpr le_rfl⟩ 0)) -
    (Real.log (mass t 0) - Real.log (mass ⟨0, Set.mem_Ici.mpr le_rfl⟩ 0))) = mass t x / mass t 0
  rw [show (Real.log (mass t x) - Real.log (mass ⟨0, Set.mem_Ici.mpr le_rfl⟩ 0)) -
      (Real.log (mass t 0) - Real.log (mass ⟨0, Set.mem_Ici.mpr le_rfl⟩ 0)) =
        Real.log (mass t x) - Real.log (mass t 0) by ring,
    Real.exp_sub, Real.exp_log (hp x), Real.exp_log (hp 0)]

-- Recover the reflected normalized path from the reflected initial-time cocycle.

private theorem reflected_forward_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] :
    Measure.map (fun p : Set.Ici (0 : ℝ) → State => fun t => reflectState (p t))
      (forwardStateLaw M P) = forwardStateLaw M (Measure.map reflectState P) := by
  let f₀ := Classical.choice (nonempty_of_isProbabilityMeasure P)
  obtain ⟨J, hJ, hJV⟩ := exists_measurable_stateRationalRetraction f₀
  let C (γ : GammaS 0) (t : Set.Ici (0 : ℝ)) :=
    J (fun x : ℚ => Real.exp (γ.2 ⟨(0,0,t.1,(x : ℝ)), le_rfl, t.2⟩ -
      γ.2 ⟨(0,0,t.1,0), le_rfl, t.2⟩))
  have hC : Measurable C := measurable_pi_iff.mpr fun t => hJ.comp (measurable_pi_iff.mpr fun x =>
    (((ContinuousMap.measurable_eval (⟨(0,0,t.1,(x : ℝ)), le_rfl, t.2⟩ : RS 0)).comp
      measurable_snd).sub ((ContinuousMap.measurable_eval (⟨(0,0,t.1,0), le_rfl, t.2⟩ : RS 0)).comp
        measurable_snd)).exp)
  let V (p : Sample M × State) (t : Set.Ici (0 : ℝ)) := sols M 0 t p.1 p.2
  let R (p : Set.Ici (0 : ℝ) → State) (t : Set.Ici (0 : ℝ)) := reflectState (p t)
  have hR : Measurable R := measurable_pi_iff.mpr fun t =>
    measurable_reflectState.comp (measurable_pi_apply t)
  have hV : Measurable V := measurable_pi_iff.mpr ((readouts_measurable_provider M).1 0).2
  have hg : Measurable (jointS M 0) := ((readouts_measurable_provider M).1 0).1
  have hread : C ∘ jointS M 0 = V := by
    funext p t
    change J (fun x : ℚ => Real.exp (bS M 0 p.1 p.2 ⟨(0,0,t.1,(x : ℝ)),le_rfl,t.2⟩ -
      bS M 0 p.1 p.2 ⟨(0,0,t.1,0),le_rfl,t.2⟩)) = V p t
    simp only [cocycle_state_evaluation, V, hJV]
  have hreflect : (C ∘ reflectWindow 0) ∘ jointS M 0 = R ∘ V := by
    funext p t
    change J (fun x : ℚ => Real.exp (bS M 0 p.1 p.2 ⟨(0,-0,t.1,-(x : ℝ)),le_rfl,t.2⟩ -
      bS M 0 p.1 p.2 ⟨(0,-0,t.1,-0),le_rfl,t.2⟩)) = reflectState (V p t)
    simp only [neg_zero, cocycle_state_evaluation]
    exact hJV (reflectState (V p t))
  have hm := congrArg (Measure.map C) (reflected_restart_law M P 0)
  unfold pS at hm
  rw [Measure.map_map hC (measurable_reflectWindow 0), Measure.map_map
    (hC.comp (measurable_reflectWindow 0)) hg, Measure.map_map hC hg,
    hreflect, hread, ← Measure.map_map hR hV] at hm
  exact hm

/-- Spatial reflection commutes with the time shifts in `subsec:ergodic`. -/
theorem reflected_ergodic_initial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_ergodic_initial M P) :
    is_ergodic_initial M (Measure.map reflectState P) := by
  let R (p : ℝ → State) (t : ℝ) := reflectState (p t)
  have hR : Measurable R := measurable_pi_iff.mpr fun t =>
    measurable_reflectState.comp (measurable_pi_apply t)
  have hf := reflected_forward_law M P
  have hRf : Measurable (fun p : Set.Ici (0 : ℝ) → State => fun t => reflectState (p t)) :=
    measurable_pi_iff.mpr fun t => measurable_reflectState.comp (measurable_pi_apply t)
  refine ⟨?_, ?_⟩
  · intro t ht
    have hd := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p ⟨t,ht⟩)) hf
    have hsol := (readouts_measurable_provider M).1 0
    rw [Measure.map_map (measurable_pi_apply _) hRf] at hd
    change Measure.map (reflectState ∘ fun p : Set.Ici (0 : ℝ) → State => p ⟨t,ht⟩) _ = _ at hd
    rw [← Measure.map_map measurable_reflectState (measurable_pi_apply _), forwardStateLaw,
      forwardStateLaw, Measure.map_map (measurable_pi_apply _) (measurable_pi_iff.mpr hsol.2),
      Measure.map_map (measurable_pi_apply _) (measurable_pi_iff.mpr hsol.2)] at hd
    change Measure.map reflectState (Measure.map (fun z : Sample M × State =>
      sols M 0 ⟨t,ht⟩ z.1 z.2) ((sampleProbability M).prod P)) = _ at hd
    rw [hP.1 t ht] at hd
    exact hd.symm
  · obtain ⟨Q, hQ, hshift, hforward, herg⟩ := hP.2
    let : IsProbabilityMeasure Q := hQ
    refine ⟨Measure.map R Q, inferInstance, ?_, ?_, ?_⟩
    · intro u
      have hs : Measurable (stateShift u) :=
        measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      rw [Measure.map_map hs hR]
      change Measure.map (R ∘ stateShift u) Q = Measure.map R Q
      rw [← Measure.map_map hR hs, hshift u]
    · let V (p : ℝ → State) (t : Set.Ici (0 : ℝ)) := p t
      have hV : Measurable V := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      rw [← hf]
      change Measure.map V (Measure.map R Q) = _
      rw [Measure.map_map hV hR, ← hforward, Measure.map_map hRf hV]
      rfl
    · intro A hA hAu
      rw [Measure.map_apply hR hA]
      apply herg (R ⁻¹' A) (hA.preimage hR)
      intro u
      have hp : MeasurePreserving R Q (Measure.map R Q) := ⟨hR, rfl⟩
      exact hp.quasiMeasurePreserving.ae (hAu u)

private def stateReflectionEquiv : State ≃ᵐ State :=
  ⟨⟨reflectState, reflectState, reflectState_involution, reflectState_involution⟩,
    measurable_reflectState, measurable_reflectState⟩

private def negSlopePoint (x : SpatialSlopePoint) : SpatialSlopePoint :=
  ⟨-x.1, neg_ne_zero.mpr x.2⟩

private theorem negSlopePoint_atTop :
    Tendsto negSlopePoint (comap (Subtype.val : SpatialSlopePoint → ℝ) atTop)
      (comap (Subtype.val : SpatialSlopePoint → ℝ) atBot) :=
  tendsto_comap_iff.mpr (tendsto_neg_atTop_atBot.comp tendsto_comap)

private theorem negSlopePoint_atBot :
    Tendsto negSlopePoint (comap (Subtype.val : SpatialSlopePoint → ℝ) atBot)
      (comap (Subtype.val : SpatialSlopePoint → ℝ) atTop) :=
  tendsto_comap_iff.mpr (tendsto_neg_atBot_atTop.comp tendsto_comap)

private theorem slope_reflect (f : State) (x : SpatialSlopePoint) :
    (stationaryLogSlope (reflectState f) x : EReal) =
      -(stationaryLogSlope f (negSlopePoint x) : EReal) := by
  change ((Real.log (f.1.1 (-x.1)) / x.1 : ℝ) : EReal) =
    -((Real.log (f.1.1 (-x.1)) / -x.1 : ℝ) : EReal)
  rw [div_neg, EReal.coe_neg, neg_neg]

/-- Spatial reflection exchanges and negates the two slopes in `la-pm`. -/
theorem reflected_slopes (P : Measure State) (lm lp : EReal)
    (h : is_deterministic_extended_slopes P lm lp) :
    is_deterministic_extended_slopes (Measure.map reflectState P) (-lp) (-lm) := by
  have right_of_left (f : State) (a : EReal) (hf : has_stationary_left_slope f a) :
      has_stationary_right_slope (reflectState f) (-a) := by
    have ht := continuous_neg.continuousAt.tendsto.comp (hf.comp negSlopePoint_atTop)
    simpa only [has_stationary_right_slope, Function.comp_def, ← slope_reflect] using ht
  have left_of_right (f : State) (a : EReal) (hf : has_stationary_right_slope f a) :
      has_stationary_left_slope (reflectState f) (-a) := by
    have ht := continuous_neg.continuousAt.tendsto.comp (hf.comp negSlopePoint_atBot)
    simpa only [has_stationary_left_slope, Function.comp_def, ← slope_reflect] using ht
  have hR : reflectState ⁻¹' {f | has_stationary_right_slope f (-lm)} =
      {f | has_stationary_left_slope f lm} := by
    ext f
    change has_stationary_right_slope (reflectState f) (-lm) ↔ has_stationary_left_slope f lm
    refine ⟨fun hf => ?_, right_of_left f lm⟩
    have ht := left_of_right (reflectState f) (-lm) hf
    simpa only [reflectState_involution f, neg_neg] using ht
  have hL : reflectState ⁻¹' {f | has_stationary_left_slope f (-lp)} =
      {f | has_stationary_right_slope f lp} := by
    ext f
    change has_stationary_left_slope (reflectState f) (-lp) ↔ has_stationary_right_slope f lp
    refine ⟨fun hf => ?_, left_of_right f lp⟩
    have ht := right_of_left (reflectState f) (-lp) hf
    simpa only [reflectState_involution f, neg_neg] using ht
  have hm : MeasurableEmbedding reflectState := stateReflectionEquiv.measurableEmbedding
  constructor
  · rw [hm.map_apply, hR]
    exact h.2
  · rw [hm.map_apply, hL]
    exact h.1

end SpeedEndpointReflection
end KPZErgodicity
end
