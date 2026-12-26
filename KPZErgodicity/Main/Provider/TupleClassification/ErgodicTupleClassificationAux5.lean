module

public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux4

@[expose] public section

namespace KPZErgodicity

section

open MeasureTheory ProbabilityTheory Filter Set
open AppendixC AppendixCExtension ErgodicTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
local instance tupleAux5SignedCocycleMeasurable : MeasurableSpace SignedCocycle := signedCocycleSigma

/-- The consistent tuple restart laws have a stationary ergodic joint extension, as in `pr:bfP3`. -/
theorem exists_stationary_tuple_extension {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass)) :
    ∃ η : Measure (TupleGamma n), IsProbabilityMeasure η ∧
      (∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r)) ∧
      (∀ u, MeasurePreserving (tupleTheta u) η η) ∧
      ∀ A : Set (TupleGamma n), MeasurableSet A →
        (∀ u : ℝ, ∀ᵐ γ ∂η, tupleTheta u γ ∈ A ↔ γ ∈ A) → η A = 0 ∨ η A = 1 := by
  let := (sample_probability_provider M).2.1
  obtain ⟨η, hprob, hη⟩ := exists_tuple_future_window_law _
    (fun r => (Measure.isProbabilityMeasure_map_iff (tupleJointS_measurable M r n).aemeasurable).2 inferInstance)
    (tuple_window_consistency M μ S hS hSm hμ)
  let := hprob
  exact ⟨η, hprob, hη, tuple_extension_ergodic M μ S hS hSm hμ η hη⟩

instance compact_ratio_box (m : ℝ) : CompactSpace (ScalarRatioWindow m) := by
  have heq : ratioEndpointBox m =
      ((Set.Icc (-m) m ×ˢ Set.Icc (-m) m) ×ˢ (Set.Icc (-m) m ×ˢ Set.Icc (-m) m)) := by
    ext q
    simp only [ratioEndpointBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    tauto
  apply isCompact_iff_compactSpace.mp
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

def boxPoint {m : ℝ} (r : ScalarRatioRestart m) (q : ScalarRatioWindow m) : RS r.1 :=
  ⟨(q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2),
    r.2.le.trans (abs_le.mp q.2.1).1, r.2.le.trans (abs_le.mp q.2.2.2.1).1⟩

noncomputable def expTupleWindow {n : ℕ} {m : ℝ} (r : ScalarRatioRestart m)
    (γ : TupleGammaS n r.1) (i : Fin n) : C(ScalarRatioWindow m, ℝ) :=
  ⟨fun q => Real.exp (γ.2 i (boxPoint r q)), Real.continuous_exp.comp ((γ.2 i).continuous.comp
    (show Continuous (boxPoint r) by unfold boxPoint; fun_prop))⟩

/-- The exponential tuple ratio readout on a compact window is measurable, as used in `thm:inv-n.ii`. -/
theorem expTupleWindow_measurable {n : ℕ} {m : ℝ} (r : ScalarRatioRestart m) :
    Measurable (expTupleWindow (n := n) r) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun q =>
    ((ContinuousMap.measurable_eval (boxPoint r q)).comp
      ((measurable_pi_apply i).comp measurable_snd)).exp

noncomputable def tupleExpBox {n : ℕ} (m : ℝ) (γ : TupleGamma n) (i : Fin n) :
    C(ScalarRatioWindow m, ℝ) :=
  ⟨fun q => Real.exp (γ.2 i (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)), by fun_prop⟩

private theorem tupleExpBox_measurable {n : ℕ} (m : ℝ) :
    Measurable (tupleExpBox (n := n) m) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun q =>
    ((ContinuousMap.measurable_eval (q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2)).comp
      ((measurable_pi_apply i).comp measurable_snd)).exp

-- In each coordinate the same Green field and the cocycle have the scalar Appendix C window law.
private theorem tuple_coordinate_extension {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (i : Fin n) :
    IsExtension M (μ.map fun f => f i) (η.map fun γ => (γ.1, γ.2 i)) := by
  let := (sample_probability_provider M).2.1
  have hA : Measurable (fun γ : TupleGamma n => (γ.1, γ.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance, fun r => ?_⟩
  have hS : Measurable (fun γ : TupleGammaS n r => (γ.1, γ.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_map (continuous_restrictS r).measurable hA]
  change η.map ((fun γ : TupleGammaS n r => (γ.1, γ.2 i)) ∘ tupleRestrictS r) = _
  rw [← Measure.map_map hS (continuous_tupleRestrictS n r).measurable, hη,
    Measure.map_map hS (tupleJointS_measurable M r n)]
  change ((sampleProbability M).prod μ).map
    (jointS M r ∘ Prod.map id (fun f => f i)) = pS M (μ.map fun f => f i) r
  rw [← Measure.map_map ((readouts_measurable_provider M).1 r).1
    (measurable_id.prodMap (measurable_pi_apply i)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id]
  rfl

-- Recover on the whole box using cocycle additivity with both integrals rooted at the cut.
private theorem tuple_generic_recovery {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    {m : ℝ} (r : ScalarRatioRestart m) :
    ∀ᵐ γ ∂η, ∀ i, is_generic_ratio_window (γ.1, γ.2 i) r.1 m (tupleExpBox m γ i) := by
  apply ae_all_iff.mpr
  intro i
  let proj (γ : TupleGamma n) : Gamma := (γ.1, γ.2 i)
  have hproj : Measurable proj := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let : IsProbabilityMeasure (μ.map fun f => f i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hγ := stationary_extension_window_properties_ae M _ _ (tuple_coordinate_extension M μ η hη i) (r.1 - 1)
  have hp : MeasurePreserving proj η (η.map proj) := ⟨hproj, rfl⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hγ] with γ hγ
  intro q
  have hsr : r.1 - 1 < r.1 := sub_lt_self _ zero_lt_one
  have hs : r.1 < q.1.1.1 := r.2.trans_le (abs_le.mp q.2.1).1
  have ht : r.1 < q.1.2.1 := r.2.trans_le (abs_le.mp q.2.2.2.1).1
  let a : Set.Ici (r.1 - 1) := ⟨r.1, hsr.le⟩
  obtain ⟨hni, hn⟩ := hγ.2.2.1 a a hsr 0 _ _ ht
  obtain ⟨hdi, hd⟩ := hγ.2.2.1 a a hsr 0 _ _ hs
  refine ⟨hs, ht, hni, hdi, hn ▸ Real.exp_pos _, hd ▸ Real.exp_pos _, ?_⟩
  change Real.exp (genericCocycle (proj γ) q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) =
    (∫ z, genericRecoveryIntegrand (proj γ) r.1 0 r.1 q.1.2.1 q.1.2.2 ht z) /
      (∫ z, genericRecoveryIntegrand (proj γ) r.1 0 r.1 q.1.1.1 q.1.1.2 hs z)
  rw [← hn, ← hd, ← Real.exp_sub]
  exact congrArg Real.exp (eq_sub_of_add_eq'
    (hγ.2.1 a ⟨_, hsr.le.trans hs.le⟩ ⟨_, hsr.le.trans ht.le⟩ 0 _ _))

private theorem tuple_window_ratio_value {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} {m : ℝ} (r : ScalarRatioRestart m) (p : TupleSample M n) (i : Fin n)
    (q : ScalarRatioWindow m) :
    expTupleWindow r (tupleJointS M r.1 p) i q =
      (physicalSolution M r.1 ⟨q.1.2.1, (boxPoint r q).2.2⟩ p.1.1 (p.2 i).1 q.1.2.2).toReal /
      (physicalSolution M r.1 ⟨q.1.1.1, (boxPoint r q).2.1⟩ p.1.1 (p.2 i).1 q.1.1.2).toReal := by
  simp only [expTupleWindow, tupleJointS, bS, ContinuousMap.coe_mk, boxPoint, Real.exp_sub]
  rw [Real.exp_log (((p.1.2 r.1 (p.2 i).1).valid _).2.2.1 _),
    Real.exp_log (((p.1.2 r.1 (p.2 i).1).valid _).2.2.1 _)]

private theorem box_tendsto {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} {m : ℝ} (hm : 0 < m) (p : TupleSample M n) (i : Fin n)
    (b : SignedCocycle) (lam : ℝ) (hlam : lam ∈ equalSignDomain b)
    (hlim : is_line_busemann_limit (M.green p.1.1) b ⟨lam, hlam⟩
      (AppendixC.stationaryDatum (positiveStaticProfile (p.2 i).1)))
    (hphysical : ∀ (r t : ℝ) (hrt : r < t) (x : ℝ),
      Integrable (fun z => GreensCDRP.greenFunction (M.green p.1.1) 1 r z t x hrt * (p.2 i).1.1 z) ∧
      (physicalSolution M r ⟨t, hrt.le⟩ p.1.1 (p.2 i).1 x).toReal =
        ∫ z, GreensCDRP.greenFunction (M.green p.1.1) 1 r z t x hrt * (p.2 i).1.1 z) :
    Tendsto (fun r => expTupleWindow r (tupleJointS M r.1 p) i) (Filter.comap Subtype.val atBot)
      (𝓝 (busemannRatioWindow b lam m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, hbound⟩ := hlim m (ε / 2) hm (half_pos hε)
  rw [Filter.eventually_comap, Filter.eventually_atBot]
  refine ⟨a, fun u hu r hru => ?_⟩
  have hra : r.1 ≤ a := hru.trans_le hu
  refine (show dist (expTupleWindow r (tupleJointS M r.1 p) i) _ ≤ ε / 2 from
    (ContinuousMap.dist_le (half_pos hε).le).mpr fun q => ?_).trans_lt (half_lt_self hε)
  obtain ⟨ratio, ⟨hrs, hrt, _, _, hvalue⟩, hclose⟩ :=
    hbound ⟨r.1, hra.trans ha.le⟩ hra q.1 q.2
  have heval : expTupleWindow r (tupleJointS M r.1 p) i q = ratio := by
    rw [tuple_window_ratio_value, (hphysical _ _ hrt _).2, (hphysical _ _ hrs _).2, hvalue]
    simp only [setIntegral_univ]
    rfl
  rw [heval, Real.dist_eq]
  exact hclose.le

noncomputable def windowCut {n : ℕ} {r : ℝ} (γ : TupleGammaS n r) :
    C(US r, ℝ) × (Fin n → C(ℝ, ℝ)) :=
  (γ.1, fun i => ⟨fun x => Real.exp (γ.2 i ⟨(r, 0, r, x), le_rfl, le_rfl⟩), by fun_prop⟩)

private theorem windowCut_measurable {n : ℕ} {r : ℝ} :
    Measurable (windowCut (n := n) (r := r)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval (⟨(r, 0, r, x), le_rfl, le_rfl⟩ : RS r)).comp
      ((measurable_pi_apply i).comp measurable_snd)).exp)

private theorem stateTupleProfile_measurable (n : ℕ) :
    Measurable (fun (f : Fin n → State) i => stateContinuousProfile (f i)) := by
  let : PolishSpace State := normalized_profile_polish.1
  let : BorelSpace State := ⟨rfl⟩
  let : BorelSpace (Fin n → State) := Pi.borelSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun x =>
    (continuous_profile_value.comp
      ((continuous_subtype_val.comp (continuous_apply i)).prodMk continuous_const)).measurable

private theorem windowCut_initial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (r : ℝ) (p : TupleSample M n) :
    windowCut (tupleJointS M r p) = (coSheS M r p.1.1, fun i => stateContinuousProfile (p.2 i)) := by
  refine Prod.ext (show (windowCut (tupleJointS M r p)).1 = coSheS M r p.1.1 from rfl) ?_
  funext i
  ext x
  exact (sols_eq_exp_bS M r ⟨r, le_rfl⟩ p.1 (p.2 i) x).symm.trans
    (congrArg (fun f : State => f.1.1 x) (sols_initial M r p.1 (p.2 i)))

private theorem tuple_extension_cut {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) (r : ℝ)
    (hη : η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r)) :
    let law := (M.probability.map (coSheS M r)).prod (μ.map (fun f i => stateContinuousProfile (f i)))
    η.map (windowCut ∘ tupleRestrictS r) = law ∧
      ((sampleProbability M).prod μ).map (windowCut ∘ tupleJointS M r) = law := by
  let := M.isProbability
  obtain ⟨_, hprob, hmap, _⟩ := sample_probability_provider M
  let := hprob
  have hG := (coSheS_future_measurable M r).mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _) le_rfl
  dsimp only
  have hprod : ((sampleProbability M).prod μ).map (windowCut ∘ tupleJointS M r) =
      (M.probability.map (coSheS M r)).prod (μ.map (fun f i => stateContinuousProfile (f i))) := by
    rw [show windowCut ∘ tupleJointS M r =
        Prod.map (coSheS M r ∘ Subtype.val) (fun f i => stateContinuousProfile (f i)) from
          funext (windowCut_initial M r),
      ← Measure.map_prod_map _ _ (hG.comp measurable_subtype_coe) (stateTupleProfile_measurable n),
      ← Measure.map_map hG measurable_subtype_coe, hmap]
  refine ⟨?_, hprod⟩
  rw [← Measure.map_map windowCut_measurable (continuous_tupleRestrictS n r).measurable, hη,
    Measure.map_map windowCut_measurable (tupleJointS_measurable M r n), hprod]

-- The evaluation sigma algebra identifies the continuous tuple law from the joint readout.
private theorem tupleRatioEval_map_injective {n : ℕ} {m : ℝ} (μ ν :
    Measure (Fin n → C(ScalarRatioWindow m, ℝ)))
    (h : μ.map (fun F i (q : ScalarRatioWindow m) => F i q) =
      ν.map (fun F i (q : ScalarRatioWindow m) => F i q)) : μ = ν := by
  let E (F : Fin n → C(ScalarRatioWindow m, ℝ)) i (q : ScalarRatioWindow m) := F i q
  have hE : Measurable E := Measurable.of_eval fun i => Measurable.of_eval fun q =>
    (ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)
  have hcomap : MeasurableSpace.comap E (inferInstance : MeasurableSpace (Fin n → ScalarRatioWindow m → ℝ)) =
      (inferInstance : MeasurableSpace (Fin n → C(ScalarRatioWindow m, ℝ))) := by
    rw [MeasurableSpace.comap_process_pi]
    change (⨆ i, MeasurableSpace.comap (fun f => E f i) inferInstance) =
      (⨆ i : Fin n, MeasurableSpace.comap (fun (f : Fin n → C(ScalarRatioWindow m, ℝ)) => f i) inferInstance)
    congr 1
    funext i
    have hEval : MeasurableSpace.comap (fun (g : C(ScalarRatioWindow m, ℝ)) q => g q)
        (inferInstance : MeasurableSpace (ScalarRatioWindow m → ℝ)) =
          (inferInstance : MeasurableSpace C(ScalarRatioWindow m, ℝ)) :=
      (MeasurableSpace.comap_process_pi (fun q (g : C(ScalarRatioWindow m, ℝ)) => g q)).trans
        ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
    rw [← hEval, MeasurableSpace.comap_comp]
    rfl
  ext A hA
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp
    (hcomap.symm ▸ hA : MeasurableSet[MeasurableSpace.comap E inferInstance] A)
  change μ.map E = ν.map E at h
  simpa only [Measure.map_apply hE hD] using congrArg (fun μ : Measure _ => μ D) h

-- The generic ratios are recovered from the normalized cut tuple and its single future field.
/-- The generic extension has the same compact-window ratio law as the joint restart, as used in `thm:inv-n.ii`. -/
theorem generic_box_restart {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    {m : ℝ} (r : ScalarRatioRestart m) :
    η.map (tupleExpBox m) =
      ((sampleProbability M).prod μ).map (expTupleWindow r ∘ tupleJointS M r.1) := by
  let := M.isProbability
  obtain ⟨_, hprob, hmap, _⟩ := sample_probability_provider M
  let := hprob
  let Q := (sampleProbability M).prod μ
  let X := expTupleWindow (n := n) r ∘ tupleJointS M r.1
  let Cut : TupleGamma n → _ := windowCut ∘ tupleRestrictS r.1
  let Init : TupleSample M n → _ := windowCut ∘ tupleJointS M r.1
  have hCut : Measurable Cut := windowCut_measurable.comp (continuous_tupleRestrictS n r.1).measurable
  have hInit : Measurable Init := windowCut_measurable.comp (tupleJointS_measurable M r.1 n)
  obtain ⟨hηcut, hQcut⟩ := tuple_extension_cut M μ η r.1 (hη r.1)
  have hpairs : η.map Cut = Q.map Init := hηcut.trans hQcut.symm
  let E (F : Fin n → C(ScalarRatioWindow m, ℝ)) i (q : ScalarRatioWindow m) := F i q
  have hE : Measurable E := Measurable.of_eval fun i => Measurable.of_eval fun q =>
    (ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)
  let K (p : C(US r.1, ℝ) × (Fin n → C(ℝ, ℝ))) i (q : ScalarRatioWindow m) :=
    (∫ z, p.1 ⟨(r.1, z, q.1.2.1, q.1.2.2), le_rfl, r.2.trans_le (abs_le.mp q.2.2.2.1).1⟩ *
      p.2 i z) /
    (∫ z, p.1 ⟨(r.1, z, q.1.1.1, q.1.1.2), le_rfl, r.2.trans_le (abs_le.mp q.2.1).1⟩ *
      p.2 i z)
  have hK : Measurable K := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun q => ?_
    have hint (t y : ℝ) (hrt : r.1 < t) : Measurable
        (fun p : C(US r.1, ℝ) × (Fin n → C(ℝ, ℝ)) =>
          ∫ z, p.1 ⟨(r.1, z, t, y), le_rfl, hrt⟩ * p.2 i z) := by
      have hcont : Continuous (fun p : (C(US r.1, ℝ) × (Fin n → C(ℝ, ℝ))) × ℝ =>
          p.1.1 ⟨(r.1, p.2, t, y), le_rfl, hrt⟩ * p.1.2 i p.2) := by fun_prop
      exact hcont.measurable.stronglyMeasurable.integral_prod_right'.measurable
    exact (hint q.1.2.1 q.1.2.2 (r.2.trans_le (abs_le.mp q.2.2.2.1).1)).div
      (hint q.1.1.1 q.1.1.2 (r.2.trans_le (abs_le.mp q.2.1).1))
  have hrec : E ∘ tupleExpBox m =ᵐ[η] K ∘ Cut := by
    filter_upwards [tuple_generic_recovery M μ η hη r] with γ hγ
    funext i q
    obtain ⟨_, _, _, _, _, _, hv⟩ := hγ i q
    exact hv
  have hbase : MeasurePreserving (fun p : TupleSample M n => p.1.1) Q M.probability :=
    (⟨measurable_subtype_coe, hmap⟩ : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability).comp measurePreserving_fst
  have hval : E ∘ X =ᵐ[Q] K ∘ Init := by
    filter_upwards [hbase.quasiMeasurePreserving.ae (physical_solution_integral_ae_provider M)] with p hp
    funext i q
    change expTupleWindow r (tupleJointS M r.1 p) i q = K (windowCut (tupleJointS M r.1 p)) i q
    rw [windowCut_initial, tuple_window_ratio_value,
      (hp _ (p.2 i).1 _ (r.2.trans_le (abs_le.mp q.2.2.2.1).1) _).2.2.2,
      (hp _ (p.2 i).1 _ (r.2.trans_le (abs_le.mp q.2.1).1) _).2.2.2]
    rfl
  apply tupleRatioEval_map_injective
  change (η.map (tupleExpBox m)).map E = (Q.map X).map E
  rw [Measure.map_map hE (tupleExpBox_measurable m), Measure.map_congr hrec,
    ← Measure.map_map hK hCut, hpairs, Measure.map_map hK hInit, ← Measure.map_congr hval,
    ← Measure.map_map hE ((expTupleWindow_measurable r).comp (tupleJointS_measurable M r.1 n))]

private theorem busemann_box_measurable {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω → SignedCocycle} (hB : Measurable B) {n : ℕ} (lam : Fin n → ℝ) (m : ℝ) :
    Measurable (fun ω i => busemannRatioWindow (B ω) (lam i) m) := by
  refine Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun q => ?_
  have hb : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b (lam i) .minus) :=
    Measurable.of_comap_le (le_iSup_of_le (lam i) (le_iSup_of_le BusemannSign.minus le_rfl))
  exact ((ContinuousMap.measurable_eval q.1).comp (hb.comp hB)).exp

/-- The finite intersection of static ratio events gives joint compact-window convergence, as used in `thm:inv-n.ii`. -/
theorem tuple_box_limit {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (B : Ω → SignedCocycle) (hB : Measurable B) (lam : Fin n → ℝ)
    (hstatic : ∀ᵐ p ∂(sampleProbability M).prod μ, ∀ i,
      ∃ h : lam i ∈ equalSignDomain (B p.1.1),
        is_line_busemann_limit (M.green p.1.1) (B p.1.1) ⟨lam i, h⟩
          (AppendixC.stationaryDatum (positiveStaticProfile (p.2 i).1)))
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (m : ℝ) (hm : 0 < m) :
    η.map (tupleExpBox m) = M.probability.map (fun (ω : Ω) i => busemannRatioWindow (B ω) (lam i) m) := by
  let := M.isProbability
  obtain ⟨_, hprob, hmap, _⟩ := sample_probability_provider M
  let := hprob
  let Q := (sampleProbability M).prod μ
  let Y (ω : Ω) i := busemannRatioWindow (B ω) (lam i) m
  have hY : Measurable Y := busemann_box_measurable hB lam m
  have hbase : MeasurePreserving (fun p : TupleSample M n => p.1.1) Q M.probability :=
    (⟨measurable_subtype_coe, hmap⟩ : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability).comp measurePreserving_fst
  let r (k : ℕ) : ScalarRatioRestart m := ⟨-((k : ℝ) + 1) - m, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hr : Tendsto r atTop (Filter.comap Subtype.val atBot) :=
    tendsto_comap_iff.mpr <| tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  let X (k : ℕ) := expTupleWindow (n := n) (r k) ∘ tupleJointS M (r k).1
  have hX (k : ℕ) : Measurable (X k) :=
    (expTupleWindow_measurable _).comp (tupleJointS_measurable M _ n)
  -- Intersect the static events before applying the supremum estimate to each coordinate.
  have hconv : ∀ᵐ p ∂Q, Tendsto (fun k => X k p) atTop (𝓝 (Y p.1.1)) := by
    filter_upwards [hstatic, hbase.quasiMeasurePreserving.ae (physical_solution_integral_ae_provider M)]
      with p hp hphys
    apply tendsto_pi_nhds.mpr
    intro i
    obtain ⟨hi, hlim⟩ := hp i
    exact (box_tendsto M hm p i _ _ hi hlim fun r t hrt x =>
      ⟨(hphys r (p.2 i).1 t hrt x).1, (hphys r (p.2 i).1 t hrt x).2.2.2⟩).comp hr
  -- For each cut the recovered generic ratio box has the law of the independent restart.
  have hlaw (k : ℕ) : Q.map (X k) = η.map (tupleExpBox m) :=
    (generic_box_restart M μ η hη (r k)).symm
  let pQ : ProbabilityMeasure (TupleSample M n) := ⟨Q, inferInstance⟩
  let pη : ProbabilityMeasure (TupleGamma n) := ⟨η, inferInstance⟩
  have hweak := map_eq_of_ae_tendsto_of_map_eq pQ pη X (fun _ => tupleExpBox m)
    (Y ∘ fun p => p.1.1) (tupleExpBox m) hX (fun _ => tupleExpBox_measurable m)
    (hY.comp hbase.measurable) (tupleExpBox_measurable m) (fun k => Subtype.ext (hlaw k))
    hconv (ae_of_all _ fun _ => tendsto_const_nhds)
  have heq := congrArg (fun p : ProbabilityMeasure (Fin n → C(ScalarRatioWindow m, ℝ)) =>
    (p : Measure (Fin n → C(ScalarRatioWindow m, ℝ)))) hweak
  change Q.map (Y ∘ fun p => p.1.1) = η.map (tupleExpBox m) at heq
  rw [← Measure.map_map hY hbase.measurable, hbase.map_eq] at heq
  exact heq.symm

private theorem busemann_sample_state_measurable
    (P : Measure HermiteSobolev.HDual) (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B)
    {n : ℕ} (lam : Fin n → ℝ) :
    Measurable (fun ω : BusemannTupleSample P B lam => busemannTupleState lam ⟨B ω.1, ω.2⟩) := by
  let p : BusemannTupleSample P B lam → NullMeasurableSpace HermiteSobolev.HDual P := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hB' : Measurable (fun ω : NullMeasurableSpace HermiteSobolev.HDual P => B ω) := hB
  exact (busemannTupleState_measurable lam).comp ((hB'.comp hp).subtype_mk)

-- Comparing the window laws through evaluations keeps the recovery integral on its guarded endpoints.
/-- The Busemann compact-window law agrees with a joint tuple restart, using the cut law in `thm:inv-n.ii`. -/
theorem busemann_box_restart
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (M : SHEModel (NullMeasurableSpace HermiteSobolev.HDual P))
    (hMP : M.probability = HermiteSobolev.completedMeasure P) (hMZ : M.green = Z)
    {n : ℕ} (lam : Fin n → ℝ) {m : ℝ} (r : ScalarRatioRestart m)
    (hβ : MeasurePreserving (Subtype.val : BusemannTupleSample P B lam → _)
      (busemannTupleSampleMeasure P B lam) M.probability)
    (hcut : busemannTupleClassCutLaw P Z B lam r.1 =
      (busemannTupleClassLaw P B lam r.1).prod (tupleFutureGreenLaw P Z r.1)) :
    @Measure.map (NullMeasurableSpace HermiteSobolev.HDual P) (Fin n → C(ScalarRatioWindow m, ℝ))
      NullMeasurableSpace.instMeasurableSpace inferInstance
      (fun ω i => busemannRatioWindow (B ω) (lam i) m) M.probability =
      ((sampleProbability M).prod ((busemannTuplePathLaw P B lam).map (fun p => p r.1))).map
        (expTupleWindow r ∘ tupleJointS M r.1) := by
  let β := busemannTupleSampleMeasure P B lam
  let U (ω : BusemannTupleSample P B lam) := busemannTupleState lam ⟨B ω.1, ω.2⟩
  let ν := (busemannTuplePathLaw P B lam).map (fun p => p r.1)
  let Q := (sampleProbability M).prod ν
  let G (ω : NullMeasurableSpace HermiteSobolev.HDual P) := tupleFutureGreen (Z ω) r.1
  let X := expTupleWindow (n := n) r ∘ tupleJointS M r.1
  let Y (ω : NullMeasurableSpace HermiteSobolev.HDual P) i := busemannRatioWindow (B ω) (lam i) m
  have hX : Measurable X := (expTupleWindow_measurable r).comp (tupleJointS_measurable M _ n)
  have hY : Measurable Y := @busemann_box_measurable
    (NullMeasurableSpace HermiteSobolev.HDual P) NullMeasurableSpace.instMeasurableSpace B hB.1 n lam m
  have hG : Measurable G := by
    have h := futureGreen_measurable M r.1
    rw [hMZ] at h
    exact h.mono (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _) le_rfl
  have hU := busemann_sample_state_measurable P B hB.1 lam
  have hUr : Measurable (fun ω => U ω r.1) := (measurable_pi_apply r.1).comp hU
  obtain ⟨_, hsProb, hsMap, _⟩ := sample_probability_provider M
  let := hsProb
  let := M.isProbability
  let : IsProbabilityMeasure ν := by
    have : IsProbabilityMeasure β := (Measure.isProbabilityMeasure_map_iff hβ.measurable.aemeasurable).mp
      (hβ.map_eq.symm ▸ M.isProbability)
    change IsProbabilityMeasure ((β.map U).map (fun f => f r.1))
    rw [Measure.map_map (measurable_pi_apply r.1) hU]
    exact (Measure.isProbabilityMeasure_map_iff hUr.aemeasurable).mpr inferInstance
  let J (ω : BusemannTupleSample P B lam) := (U ω r.1, G ω.1)
  let I (p : TupleSample M n) := (p.2, G p.1.1)
  have hJ : Measurable J := hUr.prodMk (hG.comp measurable_subtype_coe)
  have hI : Measurable I := measurable_snd.prodMk (hG.comp measurable_fst.subtype_coe)
  have hC := continuousTupleClass_measurableEmbedding n
  have hpair : β.map J = Q.map I := by
    -- Undo the class embedding on the whole tuple while keeping the same future field.
    have he : MeasurableEmbedding (Prod.map continuousTupleClass
        (id : C(TupleFutureGreenDomain r.1, ℝ) → C(TupleFutureGreenDomain r.1, ℝ))) :=
      hC.prodMap MeasurableEmbedding.id
    have hprod : β.map J = ν.prod (M.probability.map G) := by
      apply he.map_injective
      change busemannTupleClassCutLaw P Z B lam r.1 =
        (ν.prod (M.probability.map G)).map (Prod.map continuousTupleClass id)
      rw [← Measure.map_prod_map _ _ hC.measurable measurable_id, Measure.map_id,
        Measure.map_map hC.measurable (measurable_pi_apply r.1), hMP]
      exact hcut
    rw [hprod]
    change ν.prod (M.probability.map G) =
      Q.map ((Prod.map id (G ∘ (Subtype.val : Sample M → _))) ∘ Prod.swap)
    rw [← Measure.map_map (measurable_id.prodMap (hG.comp measurable_subtype_coe))
      measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ measurable_id (hG.comp measurable_subtype_coe),
      Measure.map_id, ← Measure.map_map hG measurable_subtype_coe, hsMap]
  let E (F : Fin n → C(ScalarRatioWindow m, ℝ)) i (q : ScalarRatioWindow m) := F i q
  have hE : Measurable E := Measurable.of_eval fun i => Measurable.of_eval fun q =>
    (ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)
  let strict {q : ScalarRatioWindow m} (h : |q.1.1.1| ≤ m) := r.2.trans_le (abs_le.mp h).1
  let K (p : (Fin n → State) × C(TupleFutureGreenDomain r.1, ℝ)) i (q : ScalarRatioWindow m) :=
    (∫ z, p.2 ⟨⟨(r.1, z, q.1.2.1, q.1.2.2),
      r.2.trans_le (abs_le.mp q.2.2.2.1).1⟩, le_rfl⟩ * (p.1 i).1.1 z) /
    (∫ z, p.2 ⟨⟨(r.1, z, q.1.1.1, q.1.1.2), strict q.2.1⟩, le_rfl⟩ * (p.1 i).1.1 z)
  have hK : Measurable K := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun q => ?_
    have hint (t x : ℝ) (hrt : r.1 < t) : Measurable (fun p :
        (Fin n → State) × C(TupleFutureGreenDomain r.1, ℝ) =>
          ∫ z, p.2 ⟨⟨(r.1, z, t, x), hrt⟩, le_rfl⟩ * (p.1 i).1.1 z) := by
      let : PolishSpace State := normalized_profile_polish.1
      let : BorelSpace State := ⟨rfl⟩
      let : BorelSpace (Fin n → State) := Pi.borelSpace
      let : LocallyCompactSpace (TupleFutureGreenDomain r.1) :=
        (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
      have hc : Continuous (fun p : ((Fin n → State) × C(TupleFutureGreenDomain r.1, ℝ)) × ℝ =>
          p.1.2 ⟨⟨(r.1, p.2, t, x), hrt⟩, le_rfl⟩) :=
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))
      let pval : C((((Fin n → State) × C(TupleFutureGreenDomain r.1, ℝ)) × ℝ), Profile) :=
        ⟨fun p => (p.1.1 i).1, continuous_subtype_val.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst))⟩
      have hf : Continuous (fun p : ((Fin n → State) × C(TupleFutureGreenDomain r.1, ℝ)) × ℝ =>
          (p.1.1 i).1.1 p.2) := continuous_profile_value_provider.comp
        (pval.continuous.prodMk continuous_snd)
      exact (hc.mul hf).measurable.stronglyMeasurable.integral_prod_right'.measurable
    exact (hint q.1.2.1 q.1.2.2 (r.2.trans_le (abs_le.mp q.2.2.2.1).1)).div
      (hint q.1.1.1 q.1.1.2 (strict q.2.1))
  -- Recovery at the shared cut gives the Busemann cocycle ratio, with both integrals positive.
  have hBval : E ∘ Y ∘ Subtype.val =ᵐ[β] K ∘ J := by
    obtain ⟨A, hA, hAone, hrec⟩ := original_busemann_signed_recovery_event P W hW Z hZ B hB
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
    have hae := (mem_ae_iff_prob_eq_one hA).mpr hAone
    have hadd := original_noise_busemann_additivity P W Z B hB
    filter_upwards [hβ.quasiMeasurePreserving.ae (hMP.symm ▸ hae),
      hβ.quasiMeasurePreserving.ae (hMP.symm ▸ hadd)] with ω hω ha
    funext i q
    have hs := r.2.trans_le (abs_le.mp q.2.1).1
    have ht := r.2.trans_le (abs_le.mp q.2.2.2.1).1
    have hn := (hrec ω.1 hω r.1 q.1.2.1 r.1 0 q.1.2.2 (lam i) .minus ht).2.2
    have hd := (hrec ω.1 hω r.1 q.1.1.1 r.1 0 q.1.1.2 (lam i) .minus hs).2.2
    change Real.exp (B ω.1 (lam i) .minus q.1) =
      (∫ z, signedRecoveryIntegrand (Z ω.1) (B ω.1 (lam i) .minus) r.1 0 r.1 q.1.2.1 q.1.2.2 ht z) /
      (∫ z, signedRecoveryIntegrand (Z ω.1) (B ω.1 (lam i) .minus) r.1 0 r.1 q.1.1.1 q.1.1.2 hs z)
    rw [← hn, ← hd, ← Real.exp_sub]
    exact congrArg Real.exp (eq_sub_of_add_eq' (ha (lam i) .minus r.1 0 _ _ _ _))
  have hbase : MeasurePreserving (fun p : TupleSample M n => p.1.1) Q M.probability := by
    exact (⟨measurable_subtype_coe, hsMap⟩ : MeasurePreserving (Subtype.val : Sample M → _)
      (sampleProbability M) M.probability).comp measurePreserving_fst
  -- The physical solution gives the same two integrals for an independent restart.
  have hXval : E ∘ X =ᵐ[Q] K ∘ I := by
    filter_upwards [hbase.quasiMeasurePreserving.ae (physical_solution_integral_ae_provider M)] with p hp
    funext i q
    change expTupleWindow r (tupleJointS M r.1 p) i q = _
    rw [tuple_window_ratio_value, (hp _ (p.2 i).1 _ (r.2.trans_le (abs_le.mp q.2.2.2.1).1) _).2.2.2,
      (hp _ (p.2 i).1 _ (r.2.trans_le (abs_le.mp q.2.1).1) _).2.2.2]
    simp only [K, I, G, ← hMZ, Function.comp_apply]
    rfl
  have hcoords : (M.probability.map Y).map E = (Q.map X).map E := by
    rw [← hβ.map_eq, Measure.map_map hY hβ.measurable, Measure.map_map hE (hY.comp hβ.measurable)]
    change β.map (E ∘ Y ∘ Subtype.val) = _
    rw [Measure.map_congr hBval, ← Measure.map_map hK hJ, hpair, Measure.map_map hK hI,
      ← Measure.map_congr hXval, ← Measure.map_map hE hX]
  exact tupleRatioEval_map_injective _ _ hcoords


end
end KPZErgodicity
