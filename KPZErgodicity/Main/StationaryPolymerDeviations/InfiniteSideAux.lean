module

public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.State.ProfileBorelCoordinates
public import GreensCDRP.Chaos.Transform.MultipleIntegral
public import GreensCDRP.WalshChaos.RhoKReflection
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
public import GaussianAnalysis.Transform.Pullback

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped ENNReal Topology

private def reflectCoordinates : C(ℝ × ℝ × ℝ × ℝ, ℝ × ℝ × ℝ × ℝ) :=
  ⟨fun q => (q.1, -q.2.1, q.2.2.1, -q.2.2.2), by fun_prop⟩

private def reflectOrdered : C(↥GreensCDRP.timeOrderedQuadruples × ℝ,
    ↥GreensCDRP.timeOrderedQuadruples × ℝ) :=
  ⟨fun q => (⟨reflectCoordinates q.1.1, q.1.2⟩, q.2),
    ((reflectCoordinates.continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd⟩

private def reflectStrict : C(↥GreensCDRP.strictTimeOrderedQuadruples,
    ↥GreensCDRP.strictTimeOrderedQuadruples) :=
  ⟨fun q => ⟨reflectCoordinates q.1, q.2⟩,
    (reflectCoordinates.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem heat_reflect (t x y : ℝ) :
    GreensCDRP.heat t (-x - -y) = GreensCDRP.heat t (x-y) := by
  rw [show -x - -y = y - x by ring, GreensCDRP.heat_sub_comm]

private theorem exists_reflectedSHEModel
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∃ Mr : SHEModel Ω, Mr.probability = M.probability ∧
      ∀ ω, Mr.green ω = (M.green ω).comp reflectOrdered := by
  -- Pull back white noise and every chaos term by the same spatial reflection.
  obtain ⟨F, hFq, hFm⟩ := GreensCDRP.plane_spaceReflection_map_volume
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    simpa only [inv_one, ENNReal.ofReal_one, one_smul] using hFm
  obtain ⟨S, U, hS, hU, hW, hI⟩ :=
    GaussianAnalysis.exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback
      volume M.probability M.noise M.whiteNoise F 1 one_pos hF
  let Zr : GreensCDRP.NormalizedGreenField Ω := fun ω => (M.green ω).comp reflectOrdered
  obtain ⟨hm, I, hIp, hrep⟩ := M.rnField
  have hZr : GreensCDRP.IsNormalizedGreenField M.probability (fun f => M.noise (S f)) Zr := by
    refine ⟨?_, fun k => (I k).comp (U k).toContinuousLinearMap,
      fun k => hI k (I k) (hIp k), ?_⟩
    · let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
        GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
      apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact (ContinuousMap.measurable_eval (reflectOrdered q)).comp hm
    intro s y t x β h
    have hp := hrep s (-y) t (-x) β h
    refine ⟨?_, hp.2.1, hp.2.2⟩
    intro hst
    obtain ⟨V, ⟨g, hg, hlim⟩, heq⟩ := hp.1 hst
    let g' (k : ℕ) := U k (g k)
    have hmp : MeasurePreserving F volume volume := ⟨F.measurable, hFm⟩
    have hmpk (k : ℕ) : MeasurePreserving (fun q : Fin k → ℝ × ℝ => fun i => F (q i))
        volume volume := measurePreserving_pi _ _ fun _ => hmp
    have hcomp (k : ℕ) (hk : 1 ≤ k) :
        (g' k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun q => GreensCDRP.rhoK k s y t x q / GreensCDRP.heat (t-s) (x-y) := by
      filter_upwards [hU k (g k), (hmpk k).quasiMeasurePreserving.ae_eq_comp (hg k hk)]
        with q hq hq'
      have hkernel := GreensCDRP.rhoK_space_reflection k s y t x q
      simp only [Function.comp_apply, hFq] at hq'
      simpa only [g', Real.sqrt_one, one_pow, one_mul, hFq, hq', hkernel, heat_reflect] using hq
    refine ⟨V, ⟨g', hcomp, ?_⟩, heq⟩
    refine Tendsto.congr (fun n => Finset.sum_congr rfl fun k hk => ?_) hlim
    have hk1 := (Finset.mem_Icc.mp hk).1
    exact (GreensCDRP.transport_term M.probability M.noise k (I k) (hIp k)
      F _ hF (Real.sqrt 1) β β 1 (U k) (hU k)
      _ _ (g k) (g' k) (hg k hk1) (hcomp k hk1) (by
        intro q
        simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
        simpa only [neg_neg, heat_reflect] using congrArg
          (fun r => β^k * (r / GreensCDRP.heat (t-s) (x-y)))
          (GreensCDRP.rhoK_space_reflection k s (-y) t (-x) q))).symm
  refine ⟨{ M with
    noise := fun f => M.noise (S f)
    whiteNoise := hW
    green := Zr
    rnField := hZr
    noise_covariance := ?_ }, rfl, fun _ => rfl⟩
  -- Spatial reflection of the noise tests commutes with the given time shift.
  intro u f g hg
  apply M.noise_covariance u (S f) (S g)
  have hshift : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + -u, q.2)) volume volume := by
    simpa only [Prod.add_def, add_zero] using
      (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0))
  have hmp : MeasurePreserving F volume volume := ⟨F.measurable, hFm⟩
  filter_upwards [hS g, hshift.quasiMeasurePreserving.ae_eq_comp (hS f),
    hmp.quasiMeasurePreserving.ae_eq_comp hg] with q h1 h2 h3
  simp only [GreensCDRP.shiftFun, Function.comp_apply, hFq, Real.sqrt_one, one_mul, add_zero] at h1 h2 h3 ⊢
  exact h1.trans (h3.trans h2.symm)

private def reflectProfile (f : Profile) : Profile := by
  refine ⟨fun x => f.1 (-x), f.2.1.comp continuous_neg, fun x => f.2.2.1 (-x), ?_⟩
  intro a ha
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    (show Measurable (fun x => ENNReal.ofReal (Real.exp (-(a * x^2)) * f.1 x)) from
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul f.2.1).measurable.ennreal_ofReal)
  simp only [neg_sq] at h
  exact h.trans_lt (f.2.2.2 a ha)

private def reflectStateFun (f : State) : State :=
  ⟨reflectProfile f.1, by simpa only [reflectProfile, neg_zero] using f.2⟩

private theorem reflectStateFun_measurable : Measurable reflectStateFun := by
  apply (measurable_state_iff _).mpr
  intro q
  exact continuous_profile_value.comp (continuous_subtype_val.prodMk continuous_const) |>.measurable

private def reflectState : State ≃ᵐ State where
  toFun := reflectStateFun
  invFun := reflectStateFun
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact congrArg f.1.1 (neg_neg x)
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact congrArg f.1.1 (neg_neg x)
  measurable_toFun := reflectStateFun_measurable
  measurable_invFun := reflectStateFun_measurable

/-- Spatial reflection of both coordinates of the extension in `Qb-LDP3`. -/
def genericDeviationReflectGamma (γ : Gamma) : Gamma :=
  (γ.1.comp ⟨fun q => ⟨(q.1.1, -q.1.2.1, q.1.2.2.1, -q.1.2.2.2), q.2⟩, by fun_prop⟩,
   γ.2.comp ⟨fun q => (q.1, -q.2.1, q.2.2.1, -q.2.2.2), by fun_prop⟩)

/-- The spatial reflection on the joint continuous Green and cocycle carrier is
measurable, as required for the law transfer in `Qb-LDP3`. -/
theorem genericDeviationReflectGamma_measurable : Measurable genericDeviationReflectGamma :=
  (ContinuousMap.measurable_iff_eval.mpr fun q =>
    (ContinuousMap.measurable_eval (reflectStrict q)).comp measurable_fst).prodMk
    (ContinuousMap.measurable_iff_eval.mpr fun q =>
      (ContinuousMap.measurable_eval (reflectCoordinates q)).comp measurable_snd)

private theorem reflectedPhysicalSolution {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (hgreen : ∀ ω, Mr.green ω = (M.green ω).comp reflectOrdered)
    (S : ℝ) (t : Set.Ici S) (ω : Ω) (f : Profile) (x : ℝ) :
    physicalSolution Mr S t ω (reflectProfile f) x = physicalSolution M S t ω f (-x) := by
  unfold physicalSolution
  split_ifs with ht
  · have hkernel (M₀ : SHEModel Ω) (x₀ : ℝ) :
        Measurable (fun y : ℝ => ENNReal.ofReal (GreensCDRP.heat (t.1-S) (x₀-y) *
          M₀.green ω (⟨(S, y, t.1, x₀), ht.le⟩, 1))) := by
      have hg : Continuous (fun y : ℝ => M₀.green ω (⟨(S, y, t.1, x₀), ht.le⟩, 1)) :=
        (M₀.green ω).continuous.comp (by fun_prop)
      exact (((GreensCDRP.HeatKernel.continuous_heat_space _).comp
        (continuous_const.sub continuous_id)).mul hg).measurable.ennreal_ofReal
    have hf := f.2.1.measurable.ennreal_ofReal
    have hfr := (f.2.1.comp continuous_neg).measurable.ennreal_ofReal
    simp only [GreensCDRP.superposition, density, reflectProfile]
    refine (lintegral_withDensity_eq_lintegral_mul volume hfr (hkernel Mr x)).trans
      (?_ : _ = _)
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul volume hf (hkernel M (-x))).symm
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
      (hf.mul (hkernel M (-x)))
    simpa only [hgreen, reflectOrdered, reflectCoordinates, reflectProfile,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp_apply, Pi.mul_apply,
      heat_reflect] using he
  · rfl

private def reflectFuture (S : ℝ) (γ : GammaS S) : GammaS S :=
  (γ.1.comp ⟨fun q => ⟨reflectCoordinates q.1, q.2⟩,
      (reflectCoordinates.continuous.comp continuous_subtype_val).subtype_mk _⟩,
   γ.2.comp ⟨fun q => ⟨reflectCoordinates q.1, q.2⟩,
      (reflectCoordinates.continuous.comp continuous_subtype_val).subtype_mk _⟩)

private theorem reflectFuture_measurable (S : ℝ) : Measurable (reflectFuture S) :=
  (ContinuousMap.measurable_iff_eval.mpr fun q =>
    (ContinuousMap.measurable_eval (⟨reflectCoordinates q.1, q.2⟩ : US S)).comp
      measurable_fst).prodMk
    (ContinuousMap.measurable_iff_eval.mpr fun q =>
      (ContinuousMap.measurable_eval (⟨reflectCoordinates q.1, q.2⟩ : RS S)).comp measurable_snd)

private theorem commonSample_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (A : Set Ω) (hA : MeasurableSet A) (ha : A ∈ ae M.probability)
    (hsub : ∀ ω ∈ A, IsRegularSample M ω) :
    MeasurePreserving (fun ω : A => (⟨ω.1, hsub ω.1 ω.2⟩ : Sample M))
      (M.probability.comap (Subtype.val : A → Ω)) (sampleProbability M) := by
  obtain ⟨hm, _, hmap, _⟩ := sample_probability_provider M
  let i : Sample M → Ω := Subtype.val
  let f : A → Sample M := fun ω => ⟨ω.1, hsub ω.1 ω.2⟩
  let ρ := M.probability.comap (Subtype.val : A → Ω)
  have hf : Measurable f := measurable_subtype_coe.subtype_mk
  change MeasurePreserving f ρ (sampleProbability M)
  refine ⟨hf, ?_⟩
  apply (show MeasurableEmbedding i from MeasurableEmbedding.subtype_coe hm).map_injective
  have hmapf := Measure.map_map (μ := ρ) (g := i) (f := f) measurable_subtype_coe hf
  rw [hmapf]
  change Measure.map (Subtype.val : A → Ω) (M.probability.comap Subtype.val) = _
  rw [(MeasurableEmbedding.subtype_coe hA).map_comap, Subtype.range_val, hmap]
  exact Measure.restrict_eq_self_of_ae_mem ha

private theorem reflectSols {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (hg : ∀ ω, Mr.green ω = (M.green ω).comp reflectOrdered)
    (S : ℝ) (t : Set.Ici S) (ω : Sample M) (ωr : Sample Mr) (hω : ωr.1 = ω.1)
    (f : State) :
    sols Mr S t ωr (reflectState f) = reflectState (sols M S t ω f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (physicalSolution Mr S t ωr.1 (reflectProfile f.1) x).toReal /
      (physicalSolution Mr S t ωr.1 (reflectProfile f.1) 0).toReal =
    (physicalSolution M S t ω.1 f.1 (-x)).toReal / (physicalSolution M S t ω.1 f.1 0).toReal
  rw [hω, reflectedPhysicalSolution M Mr hg, reflectedPhysicalSolution M Mr hg, neg_zero]

private theorem reflectJoint {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (hg : ∀ ω, Mr.green ω = (M.green ω).comp reflectOrdered)
    (S : ℝ) (ω : Sample M) (ωr : Sample Mr) (hω : ωr.1 = ω.1)
    (f : State) :
    jointS Mr S (ωr, reflectState f) = reflectFuture S (jointS M S (ω, f)) := by
  apply Prod.ext
  · ext q
    simp only [jointS, reflectFuture, ContinuousMap.comp_apply, coSheS,
      ContinuousMap.coe_mk, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, hω, hg,
      reflectCoordinates, reflectOrdered, heat_reflect]
  · ext q
    simp only [jointS, reflectFuture, ContinuousMap.comp_apply, bS, ContinuousMap.coe_mk,
      reflectCoordinates]
    change Real.log (physicalSolution Mr S ⟨q.1.2.2.1, q.2.2⟩ ωr.1
        (reflectProfile f.1) q.1.2.2.2).toReal -
        Real.log (physicalSolution Mr S ⟨q.1.1, q.2.1⟩ ωr.1 (reflectProfile f.1) q.1.2.1).toReal = _
    rw [hω, reflectedPhysicalSolution M Mr hg, reflectedPhysicalSolution M Mr hg]

private theorem reflectRestartLaws {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (hprob : Mr.probability = M.probability)
    (hg : ∀ ω, Mr.green ω = (M.green ω).comp reflectOrdered)
    (P : Measure State) [IsProbabilityMeasure P] :
    (∀ S, pS Mr (P.map reflectState) S = (pS M P S).map (reflectFuture S)) ∧
    (∀ S (t : Set.Ici S),
      Measure.map (fun z : Sample Mr × State => sols Mr S t z.1 z.2)
          ((sampleProbability Mr).prod (P.map reflectState)) =
        Measure.map (fun z : Sample M × State => reflectState (sols M S t z.1 z.2))
          ((sampleProbability M).prod P)) ∧
    forwardStateLaw Mr (P.map reflectState) =
      (forwardStateLaw M P).map (fun x t => reflectState (x t)) := by
  -- Use the same noise sample in the two restart maps, on their common regular domain.
  let A : Set Ω := {ω | IsRegularSample M ω} ∩ {ω | IsRegularSample Mr ω}
  have hA : MeasurableSet A :=
    (sample_probability_provider M).1.inter (sample_probability_provider Mr).1
  have hAr := physical_solution_regular_ae_provider Mr
  rw [hprob] at hAr
  have hAf : A ∈ ae M.probability := (physical_solution_regular_ae_provider M).and hAr
  let i (ω : A) : Sample M := ⟨ω.1, ω.2.1⟩
  let j (ω : A) : Sample Mr := ⟨ω.1, ω.2.2⟩
  let ρ := M.probability.comap (Subtype.val : A → Ω)
  have hi : MeasurePreserving i ρ (sampleProbability M) :=
    commonSample_measurePreserving M A hA hAf (fun _ h => h.1)
  have hj : MeasurePreserving j ρ (sampleProbability Mr) := by
    have hAf' : A ∈ ae Mr.probability := hprob ▸ hAf
    have h := commonSample_measurePreserving Mr A hA hAf' (fun _ h => h.2)
    rwa [hprob] at h
  let k := Prod.map i (id : State → State)
  let kr := Prod.map j (reflectState : State → State)
  let : IsProbabilityMeasure (sampleProbability M) := (sample_probability_provider M).2.1
  let : IsProbabilityMeasure (sampleProbability Mr) := (sample_probability_provider Mr).2.1
  let : IsProbabilityMeasure (ρ.map i) := hi.map_eq ▸ inferInstanceAs
    (IsProbabilityMeasure (sampleProbability M))
  let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_of_map hi.aemeasurable
  have hk : MeasurePreserving k (ρ.prod P) ((sampleProbability M).prod P) :=
    hi.prod (MeasurePreserving.id _)
  have hkr : MeasurePreserving kr (ρ.prod P)
      ((sampleProbability Mr).prod (P.map reflectState)) :=
    hj.prod ⟨reflectState.measurable, rfl⟩
  have transport {Y : Type} [MeasurableSpace Y]
      (F : Sample M × State → Y) (Fr : Sample Mr × State → Y)
      (hF : Measurable F) (hFr : Measurable Fr)
      (he : ∀ ω : A, ∀ f, Fr (j ω, reflectState f) = F (i ω, f)) :
      Measure.map Fr ((sampleProbability Mr).prod (P.map reflectState)) =
        Measure.map F ((sampleProbability M).prod P) := by
    rw [← hk.map_eq, ← hkr.map_eq, Measure.map_map hF hk.measurable,
      Measure.map_map hFr hkr.measurable]
    exact congrArg (fun g => Measure.map g (ρ.prod P)) (funext fun z => he z.1 z.2)
  refine ⟨?_, ?_, ?_⟩
  · intro S
    have hFm := (readouts_measurable_provider M).1 S |>.1
    unfold pS
    rw [Measure.map_map (reflectFuture_measurable S) hFm]
    exact transport _ _ ((reflectFuture_measurable S).comp hFm)
      ((readouts_measurable_provider Mr).1 S |>.1)
      (fun ω f => reflectJoint M Mr hg S (i ω) (j ω) rfl f)
  · intro S t
    exact transport _ _ (reflectState.measurable.comp ((readouts_measurable_provider M).1 S |>.2 t))
      ((readouts_measurable_provider Mr).1 S |>.2 t)
      (fun ω f => reflectSols M Mr hg S t (i ω) (j ω) rfl f)
  · have hF (M₀ : SHEModel Ω) :
        Measurable (fun z : Sample M₀ × State => fun t : Set.Ici (0 : ℝ) => sols M₀ 0 t z.1 z.2) :=
      Measurable.of_eval ((readouts_measurable_provider M₀).1 0 |>.2)
    have hm : Measurable (fun (x : Set.Ici (0 : ℝ) → State) t => reflectState (x t)) :=
      Measurable.of_eval fun t => reflectState.measurable.comp (measurable_pi_apply t)
    unfold forwardStateLaw
    rw [Measure.map_map hm (hF M)]
    exact transport _ _ (hm.comp (hF M)) (hF Mr)
      (fun ω f => funext fun t => reflectSols M Mr hg 0 t (i ω) (j ω) rfl f)

private theorem reflectErgodicInitial {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (P : Measure State)
    (hP : is_ergodic_initial M P)
    (hsols : ∀ S (t : Set.Ici S),
      Measure.map (fun z : Sample Mr × State => sols Mr S t z.1 z.2)
          ((sampleProbability Mr).prod (P.map reflectState)) =
        Measure.map (fun z : Sample M × State => reflectState (sols M S t z.1 z.2))
          ((sampleProbability M).prod P))
    (hforward : forwardStateLaw Mr (P.map reflectState) =
      (forwardStateLaw M P).map (fun x t => reflectState (x t))) :
    is_ergodic_initial Mr (P.map reflectState) := by
  -- Conjugate the invariant marginals and the stationary two-sided state law.
  constructor
  · intro t ht
    rw [hsols]
    let F := fun z : Sample M × State => sols M 0 ⟨t, ht⟩ z.1 z.2
    calc
      _ = Measure.map reflectState (Measure.map F ((sampleProbability M).prod P)) :=
        (Measure.map_map reflectState.measurable ((readouts_measurable_provider M).1 0 |>.2 ⟨t, ht⟩)).symm
      _ = _ := congrArg (Measure.map reflectState) (hP.1 t ht)
  obtain ⟨Q, hQ, hshift, hcut, herg⟩ := hP.2
  let R := fun (x : ℝ → State) (t : ℝ) => reflectState (x t)
  have hR : Measurable R := Measurable.of_eval fun t =>
    reflectState.measurable.comp (measurable_pi_apply t)
  refine ⟨Q.map R, inferInstance, ?_, ?_, ?_⟩
  · intro u
    have hu : Measurable (stateShift u) := Measurable.of_eval fun t => measurable_pi_apply (t+u)
    rw [Measure.map_map hu hR]
    change Measure.map (R ∘ stateShift u) Q = _
    rw [← Measure.map_map hR hu, hshift]
  · let cut := fun x : ℝ → State => fun t : Set.Ici (0 : ℝ) => x t
    let R0 := fun (x : Set.Ici (0 : ℝ) → State) t => reflectState (x t)
    have hcutm : Measurable cut := Measurable.of_eval fun t => measurable_pi_apply t.1
    have hR0 : Measurable R0 := Measurable.of_eval fun t =>
      reflectState.measurable.comp (measurable_pi_apply t)
    change Measure.map cut (Q.map R) = _
    rw [Measure.map_map hcutm hR]
    change Measure.map (R0 ∘ cut) Q = _
    rw [← Measure.map_map hR0 hcutm, hcut, hforward]
  · intro F hF hInv
    rw [Measure.map_apply hR hF]
    apply herg (R ⁻¹' F) (hR hF)
    intro u
    exact ae_of_ae_map hR.aemeasurable (hInv u)

private theorem reflectExtension {Ω : Type*} [MeasurableSpace Ω]
    (M Mr : SHEModel Ω) (P : Measure State) (ν : Measure Gamma)
    (hν : IsExtension M P ν)
    (hcut : ∀ S, pS Mr (P.map reflectState) S = (pS M P S).map (reflectFuture S)) :
    IsExtension Mr (P.map reflectState) (ν.map genericDeviationReflectGamma) := by
  let : IsProbabilityMeasure ν := hν.1
  refine ⟨inferInstance, ?_⟩
  intro S
  have hr : Measurable (restrictS S) :=
    (ContinuousMap.measurable_iff_eval.mpr fun q =>
      (ContinuousMap.measurable_eval (⟨q.1, q.2.2⟩ : GreensCDRP.strictTimeOrderedQuadruples)).comp
        measurable_fst).prodMk
      (ContinuousMap.measurable_iff_eval.mpr fun q =>
        (ContinuousMap.measurable_eval (q : RS S).1).comp measurable_snd)
  rw [Measure.map_map hr genericDeviationReflectGamma_measurable]
  have he : restrictS S ∘ genericDeviationReflectGamma = reflectFuture S ∘ restrictS S := by
    funext γ
    exact Prod.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)
  rw [he, ← Measure.map_map (reflectFuture_measurable S) hr, hν.2, hcut]

private def reflectSlopePoint : SpatialSlopePoint ≃ SpatialSlopePoint where
  toFun x := ⟨-x.1, neg_ne_zero.mpr x.2⟩
  invFun x := ⟨-x.1, neg_ne_zero.mpr x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

private theorem map_reflectSlopePoint_atTop :
    map reflectSlopePoint (comap Subtype.val atTop) = comap Subtype.val atBot := by
  rw [← comap_equiv_symm, comap_comap]
  change comap ((fun x : ℝ => -x) ∘ (Subtype.val : SpatialSlopePoint → ℝ)) atTop = _
  rw [← comap_comap]
  exact congrArg (comap (Subtype.val : SpatialSlopePoint → ℝ)) (OrderIso.neg ℝ).comap_atBot

private theorem map_reflectSlopePoint_atBot :
    map reflectSlopePoint (comap Subtype.val atBot) = comap Subtype.val atTop := by
  rw [← comap_equiv_symm, comap_comap]
  change comap ((fun x : ℝ => -x) ∘ (Subtype.val : SpatialSlopePoint → ℝ)) atBot = _
  rw [← comap_comap]
  exact congrArg (comap (Subtype.val : SpatialSlopePoint → ℝ)) (OrderIso.neg ℝ).comap_atTop

private theorem reflectState_slopes (f : State) (lam : EReal) :
    (has_stationary_right_slope (reflectState f) (-lam) ↔ has_stationary_left_slope f lam) ∧
    (has_stationary_left_slope (reflectState f) (-lam) ↔ has_stationary_right_slope f lam) := by
  have hval (g : State) (x : SpatialSlopePoint) :
      (stationaryLogSlope (reflectState g) x : EReal) =
        -(stationaryLogSlope g (reflectSlopePoint x) : EReal) := by
    simp only [stationaryLogSlope, reflectState, reflectStateFun, reflectProfile,
      reflectSlopePoint, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, div_neg, EReal.coe_neg, neg_neg]
  have hright (g : State) (a : EReal) (h : has_stationary_left_slope g a) :
      has_stationary_right_slope (reflectState g) (-a) := by
    unfold has_stationary_left_slope at h
    rw [← map_reflectSlopePoint_atTop, tendsto_map'_iff] at h
    exact ((continuous_neg : Continuous (fun x : EReal => -x)).continuousAt.tendsto.comp h).congr
      fun x => (hval g x).symm
  have hleft (g : State) (a : EReal) (h : has_stationary_right_slope g a) :
      has_stationary_left_slope (reflectState g) (-a) := by
    unfold has_stationary_right_slope at h
    rw [← map_reflectSlopePoint_atBot, tendsto_map'_iff] at h
    exact ((continuous_neg : Continuous (fun x : EReal => -x)).continuousAt.tendsto.comp h).congr
      fun x => (hval g x).symm
  have he : reflectState (reflectState f) = f := reflectState.left_inv f
  exact ⟨⟨fun h => by simpa only [he, neg_neg] using hleft _ _ h, hright f lam⟩,
    ⟨fun h => by simpa only [he, neg_neg] using hright _ _ h, hleft f lam⟩⟩

/-- Spatial reflection in `Qb-LDP3` transports the stationary extension and
exchanges and negates the two deterministic slopes. -/
theorem exists_genericDeviation_reflectedExtension
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_ergodic_initial M P)
    (ν : Measure Gamma) (hν : IsExtension M P ν) :
    ∃ Mr : SHEModel Ω, ∃ Pr : Measure State, IsProbabilityMeasure Pr ∧
      is_ergodic_initial Mr Pr ∧ IsExtension Mr Pr (ν.map genericDeviationReflectGamma) ∧
      ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
        is_deterministic_extended_slopes Pr (-lamPlus) (-lamMinus) := by
  obtain ⟨Mr, hprob, hg⟩ := exists_reflectedSHEModel M
  obtain ⟨hcut, hsols, hforward⟩ := reflectRestartLaws M Mr hprob hg P
  refine ⟨Mr, P.map reflectState, inferInstance,
    reflectErgodicInitial M Mr P hP hsols hforward, reflectExtension M Mr P ν hν hcut, ?_⟩
  intro lamMinus lamPlus h
  -- The reflected right ray comes from the original left ray and conversely.
  obtain ⟨hplus, hminus⟩ := h
  constructor
  · rw [reflectState.map_apply]
    exact (congrArg P (Set.ext fun f => (reflectState_slopes f lamMinus).1)).trans hminus
  · rw [reflectState.map_apply]
    exact (congrArg P (Set.ext fun f => (reflectState_slopes f lamPlus).2)).trans hplus

private theorem map_neg_withDensity (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    Measure.map (fun u : Fin n → ℝ => -u) (volume.withDensity f) =
      volume.withDensity (fun u => f (-u)) := by
  let e := MeasurableEquiv.neg (Fin n → ℝ)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_pi (fun _ => Measure.measurePreserving_neg (volume : Measure ℝ))
  ext A hA
  change Measure.map e (volume.withDensity f) A = _
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA), withDensity_apply _ hA]
  have h := he.lintegral_map_equiv (A.indicator (fun u => f (-u))) e
  rw [← lintegral_indicator (e.measurable hA), ← lintegral_indicator hA]
  refine Eq.trans (lintegral_congr ?_) h.symm
  intro u
  by_cases hu : e u ∈ A
  · rw [Set.indicator_of_mem (show u ∈ e ⁻¹' A from hu), Set.indicator_of_mem hu]
    change f u = f (- -u)
    rw [neg_neg]
  · rw [Set.indicator_of_notMem (show u ∉ e ⁻¹' A from hu), Set.indicator_of_notMem hu]

/-- Reflection in `Qb-LDP3` pushes each rooted polymer law forward by path
negation and takes the left velocity interval to the right velocity interval. -/
theorem genericDeviation_reflectedFamily
    (γ : Gamma) (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q) :
    ∃ Qr : GenericPolymerFamily, is_generic_polymer_family (genericDeviationReflectGamma γ) Qr ∧
      ∀ b : ℝ, genericDeviationLimsup Qr 0 b = genericDeviationLimsup Q (-b) 0 := by
  let Qr : GenericPolymerFamily := fun t y => (Q t (-y)).map (fun X => -X)
  have hm (t : ℝ) : Measurable (fun X : BackwardPolymerPath t => -X) := by
    let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
    exact ContinuousMap.measurable_iff_eval.mpr fun x => (ContinuousMap.measurable_eval x).neg
  refine ⟨Qr, ?_, ?_⟩
  · intro t y
    have hroot := (hQ t (-y)).1
    constructor
    · change ∀ᵐ X ∂(Q t (-y)).toMeasure.map (fun X => -X), X ⟨t, le_rfl⟩ = y
      rw [ae_map_iff (hm t).aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval _)
        measurable_const)]
      filter_upwards [hroot] with X hX
      change -X ⟨t, le_rfl⟩ = y
      rw [hX, neg_neg]
    · intro n τ hτ ht
      let ev := fun X : BackwardPolymerPath t => fun i : Fin n => X (τ i.castSucc)
      have hev : Measurable ev := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
      have hneg : Measurable (fun u : Fin n → ℝ => -u) := measurable_neg
      have hf := (hQ t (-y)).2 n τ hτ ht
      change Measure.map ev ((Q t (-y)).toMeasure.map (fun X => -X)) = _
      rw [Measure.map_map hev (hm t)]
      change Measure.map ((fun u : Fin n → ℝ => -u) ∘ ev) (Q t (-y)).toMeasure = _
      rw [← Measure.map_map hneg hev, hf, map_neg_withDensity]
      apply congrArg (volume.withDensity (α := Fin n → ℝ))
      funext u
      congr 1
      unfold genericPolymerMeshDensity
      apply Finset.prod_congr rfl
      intro i _
      have hs : Fin.snoc (α := fun _ => ℝ) (-u) (-y) =
          (fun v : ℝ => -v) ∘ Fin.snoc (α := fun _ => ℝ) u y :=
        (Fin.comp_snoc _ _ _).symm
      rw [hs]
      rfl
  · intro b
    unfold genericDeviationLimsup
    congr 1
    funext t
    have hA : MeasurableSet (genericVelocityInterval t 0 b) := by
      have he : Measurable (fun X : BackwardPolymerPath t.1 => X ⟨0, t.2.le⟩) :=
        ContinuousMap.measurable_eval _
      exact he (measurableSet_Icc : MeasurableSet (Set.Icc (0 * t.1) (b * t.1)))
    have hmass : genericVelocityIntervalMass Qr t 0 b = genericVelocityIntervalMass Q t (-b) 0 := by
      unfold genericVelocityIntervalMass
      change ((Q t.1 (-0)).toMeasure.map (fun X => -X)) (genericVelocityInterval t 0 b) = _
      rw [neg_zero, Measure.map_apply (hm t.1) hA]
      congr 1
      ext X
      change (0 * t.1 ≤ -X ⟨0, t.2.le⟩ ∧ -X ⟨0, t.2.le⟩ ≤ b * t.1) ↔ _
      simp only [genericVelocityInterval, Set.mem_ofPred_eq, zero_mul, neg_mul]
      exact ⟨fun h => ⟨neg_le.mp h.2, neg_nonneg.mp h.1⟩,
        fun h => ⟨neg_nonneg.mpr h.2, neg_le.mpr h.1⟩⟩
    simp only [genericDeviationLogRate, hmass]

end KPZErgodicity

end
