module

public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux2

@[expose] public section

namespace KPZErgodicity

section

open MeasureTheory ProbabilityTheory Filter Set
open AppendixC AppendixCExtension ErgodicTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

-- The normalized tuple path is lifted from the same quotient witness, with every
-- forward evaluation computed using the same Green field.
private theorem tupleKernel_ergodic_path (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass)) :
    ∃ R : Measure (ℝ → Fin n → State),
      IsErgodicStationaryPathLaw (⟨μ, inferInstance⟩ : ProbabilityMeasure (Fin n → State))
        (tupleTimeKernel M n) R := by
  let := (sample_probability_provider M).2.1
  let := M.isProbability
  let e := continuousTupleClass (n := n)
  have he := continuousTupleClass_measurableEmbedding n
  obtain ⟨d, hd, hde⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => nonempty_of_isProbabilityMeasure μ)
  obtain ⟨Q, hQp, hQstat, hfwd, hQerg⟩ := hμ
  let R := Q.map fun (p : ℝ → RadonTuple n) t => d (p t)
  have hdpath : Measurable (fun (p : ℝ → RadonTuple n) t => d (p t)) :=
    Measurable.of_eval fun t => hd.comp (measurable_pi_apply t)
  let : IsProbabilityMeasure Q := hQp
  have hstat (u : ℝ) : R.map (statePathShift u) = R := by
    have hu : Measurable (statePathShift u : (ℝ → Fin n → State) → ℝ → Fin n → State) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + u)
    have hqu : Measurable (tupleTimeShift u : (ℝ → RadonTuple n) → ℝ → RadonTuple n) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + u)
    dsimp only [R]
    rw [Measure.map_map hu hdpath]
    exact ((Measure.map_map hdpath hqu).symm.trans (congrArg (Measure.map _) (hQstat u)))
  have hpair (t : ℝ≥0) : R.map (fun x => (x 0, x (t : ℝ))) = μ ⊗ₘ tupleTimeKernel M n t := by
    let V (p : ℝ≥0 → RadonTuple n) := (d (p 0), d (p t))
    let A (p : Ω × RadonTuple n) (u : ℝ≥0) := tupleEvolution S p.1 ⟨(0, u), u.2⟩ p.2
    let G (p : TupleSample M n) : Ω × RadonTuple n := Prod.map Subtype.val e p
    have hV : Measurable V := (hd.comp (measurable_pi_apply 0)).prodMk (hd.comp (measurable_pi_apply t))
    have hrest : Measurable (fun (p : ℝ → RadonTuple n) (u : ℝ≥0) => p u) :=
      Measurable.of_eval fun u => measurable_pi_apply (u : ℝ)
    have hA : Measurable A := Measurable.of_eval fun u => Measurable.of_eval fun i =>
      (hSm ⟨(0, u), u.2⟩).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hG : Measurable G := measurable_subtype_coe.prodMap he.measurable
    have hGmap : ((sampleProbability M).prod μ).map G = M.probability.prod (μ.map e) := by
      change ((sampleProbability M).prod μ).map (Prod.map Subtype.val e) = _
      rw [← Measure.map_prod_map _ _ measurable_subtype_coe he.measurable,
        (sample_probability_provider M).2.2.1]
    have hread (p : TupleSample M n) (u : ℝ≥0) : d (A (G p) u) = tupleSols M 0 ⟨(u : ℝ), u.2⟩ p := by
      have heq : A (G p) u = e (tupleSols M 0 ⟨(u : ℝ), u.2⟩ p) := by
        funext i
        change S p.1.1 ⟨(0, u), u.2⟩ (continuousStateClass (p.2 i)) =
          continuousStateClass (sols M 0 ⟨(u : ℝ), u.2⟩ p.1 (p.2 i))
        exact (hS p.1.1 ⟨(0, u), u.2⟩ _ _).mp
          ((continuous_slice_evolution_provider M p.1 0 ⟨(u : ℝ), u.2⟩ (p.2 i) _).mpr rfl)
      rw [heq]
      exact congrFun hde _
    have hpairread : V ∘ A ∘ G = fun p => (p.2, tupleSols M 0 ⟨(t : ℝ), t.2⟩ p) := by
      funext p
      exact Prod.ext ((hread p 0).trans (funext fun i => sols_initial M 0 p.1 (p.2 i))) (hread p t)
    dsimp only [R]
    rw [Measure.map_map ((measurable_pi_apply (0 : ℝ)).prodMk (measurable_pi_apply (t : ℝ))) hdpath]
    change Q.map (V ∘ (fun (p : ℝ → RadonTuple n) (u : ℝ≥0) => p u)) = _
    rw [← Measure.map_map hV hrest, hfwd]
    change (Measure.map A (M.probability.prod (μ.map e))).map V = _
    rw [Measure.map_map hV hA, ← hGmap, Measure.map_map (hV.comp hA) hG]
    exact (congrArg (Measure.map · _) hpairread).trans (tupleKernel_pair M μ 0 _)
  refine ⟨R, (Measure.isProbabilityMeasure_map_iff hdpath.aemeasurable).2 inferInstance,
    hstat, ?_, hpair, ?_⟩
  · let : IsMarkovKernel (tupleTimeKernel M n 0) := tupleKernel_markov M n 0 _
    let F (x : ℝ → Fin n → State) := (x 0, x ((0 : ℝ≥0) : ℝ))
    have hF : Measurable F := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    calc
      _ = (R.map F).map Prod.fst := (Measure.map_map measurable_fst hF).symm
      _ = _ := (congrArg (Measure.map Prod.fst) (hpair 0)).trans
        (Measure.fst_compProd μ (tupleTimeKernel M n 0))
  · intro A hA hinv
    dsimp only [R]
    rw [Measure.map_apply hdpath hA]
    apply hQerg _ (hdpath hA)
    intro u
    have hu : Measurable (statePathShift u : (ℝ → Fin n → State) → ℝ → Fin n → State) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + u)
    exact ((ae_map_iff hdpath.aemeasurable (((hA.preimage hu).mem.iff hA.mem).setOf)).mp
      ((hinv u).mono fun p hp => iff_of_eq hp))

abbrev TupleGamma (n : ℕ) :=
  C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) × (Fin n → C(ℝ × ℝ × ℝ × ℝ, ℝ))

/-- The future-window carrier in `thm:inv-n.ii`, using the domains from `UUdef`. -/
abbrev TupleGammaS (n : ℕ) (r : ℝ) := C(US r, ℝ) × (Fin n → C(RS r, ℝ))

/-- The restriction from `UUdef` applied to the common field and each cocycle. -/
def tupleRestrictS {n : ℕ} (r : ℝ) (p : TupleGamma n) : TupleGammaS n r :=
  ((restrictS r (p.1, 0)).1, fun i => (restrictS r (p.1, p.2 i)).2)

/-- Restriction between future windows, as in `pr:bfP3(a)`. -/
def tupleRestrictST {n : ℕ} {r t : ℝ} (hrt : r ≤ t) (p : TupleGammaS n r) : TupleGammaS n t :=
  ((restrictST hrt (p.1, 0)).1, fun i => (restrictST hrt (p.1, p.2 i)).2)

/-- The tuple restriction in `UUdef` is continuous in the compact-open topology. -/
theorem continuous_tupleRestrictS (n : ℕ) (r : ℝ) :
    Continuous (tupleRestrictS (n := n) r) :=
  (continuous_fst.comp ((continuous_restrictS _).comp
    (continuous_fst.prodMk continuous_const))).prodMk
      (continuous_pi fun i => continuous_snd.comp ((continuous_restrictS _).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))

/-- The future-window restrictions in `pr:bfP3(a)` are continuous. -/
theorem continuous_tupleRestrictST (n : ℕ) {r t : ℝ} (hrt : r ≤ t) :
    Continuous (tupleRestrictST (n := n) hrt) :=
  (continuous_fst.comp ((continuous_restrictST _ _ hrt).comp
    (continuous_fst.prodMk continuous_const))).prodMk
      (continuous_pi fun i => continuous_snd.comp ((continuous_restrictST _ _ hrt).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))


/-- The common future Green field and the jointly initialized cocycles in pr:bfP3(a). -/
noncomputable def tupleJointS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (r : ℝ) {n : ℕ} (p : TupleSample M n) : TupleGammaS n r :=
  (coSheS M r p.1.1, fun i => bS M r p.1 (p.2 i))

/-- The future Green field is measurable for the future noise sigma-field by `measurable_futureGreen_noiseSigma`. -/
theorem futureGreen_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (r : ℝ) :
    Measurable[GreensCDRP.noiseSigma M.probability M.noise r ⊤ (EReal.coe_lt_top r)]
      (fun ω => tupleFutureGreen (M.green ω) r) :=
  measurable_futureGreen_noiseSigma M.probability M.noise M.green M.rnField r

/-- The restricted Green field is measurable for future noise, as in `pr:bfP3(a)`. -/
theorem coSheS_future_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (r : ℝ) :
    Measurable[GreensCDRP.noiseSigma M.probability M.noise r ⊤ (EReal.coe_lt_top r)] (coSheS M r) :=
  (ContinuousMap.continuous_precomp
    (⟨fun q : US r => (⟨⟨q.1, q.2.2⟩, q.2.1⟩ : TupleFutureGreenDomain r), by fun_prop⟩ :
      C(US r, TupleFutureGreenDomain r))).measurable.comp (futureGreen_measurable M r)

/-- The joint future Green and tuple cocycle window is measurable, as in `pr:bfP3(a)`. -/
theorem tupleJointS_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (r : ℝ) (n : ℕ) : Measurable (tupleJointS M r (n := n)) :=
  (((coSheS_future_measurable M r).mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _) le_rfl).comp
      measurable_fst.subtype_coe).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp
      (((readouts_measurable_provider M).1 r).1.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))


/-- Time translation of the shared field and all tuple coordinates in pr:bfP3. -/
def tupleTheta {n : ℕ} (u : ℝ) (p : TupleGamma n) : TupleGamma n :=
  ((theta u (p.1, 0)).1, fun i => (theta u (p.1, p.2 i)).2)

/-- Time translation acts continuously on the common field and each tuple coordinate, as in `pr:bfP3(b)`. -/
theorem continuous_tupleTheta (n : ℕ) : Continuous (fun p : ℝ × TupleGamma n => tupleTheta p.1 p.2) :=
  (continuous_fst.comp (continuous_theta.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const)))).prodMk
    (continuous_pi fun i => continuous_snd.comp (continuous_theta.comp
      (continuous_fst.prodMk (continuous_snd.fst.prodMk ((continuous_apply i).comp continuous_snd.snd)))))

def tupleWindowShift {n : ℕ} (r u : ℝ) (p : TupleGammaS n (r + u)) : TupleGammaS n r :=
  (p.1.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      add_le_add_left q.2.1 u, add_lt_add_left q.2.2 u⟩, by fun_prop⟩,
    fun i => (p.2 i).comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      add_le_add_left q.2.1 u, add_le_add_left q.2.2 u⟩, by fun_prop⟩)

private theorem measurable_tupleWindowShift (n : ℕ) (r u : ℝ) :
    Measurable (tupleWindowShift (n := n) r u) := by
  apply Measurable.prodMk
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    let q' : US (r + u) := ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      add_le_add_left q.2.1 u, add_lt_add_left q.2.2 u⟩
    change Measurable ((fun g : C(US (r + u), ℝ) => g q') ∘ (Prod.fst : TupleGammaS n (r + u) → _))
    exact (ContinuousMap.measurable_eval q').comp measurable_fst
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    let q' : RS (r + u) := ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      add_le_add_left q.2.1 u, add_le_add_left q.2.2 u⟩
    change Measurable ((fun g : C(RS (r + u), ℝ) => g q') ∘ (fun p : TupleGammaS n (r + u) => p.2 i))
    exact (ContinuousMap.measurable_eval q').comp ((measurable_pi_apply i).comp measurable_snd)

private theorem tupleRestrictS_theta {n : ℕ} (r u : ℝ) :
    tupleRestrictS r ∘ (tupleTheta (n := n) u) =
      tupleWindowShift r u ∘ tupleRestrictS (r + u) := rfl

/-- The joint tuple window is measurable in the future noise and the whole initial tuple, as in `pr:bfP3(a)`. -/
theorem tupleJointS_future (M : SHEModel Ω) (r : ℝ) (n : ℕ) :
    Measurable[(sampleFuture M r).prod inferInstance] (tupleJointS M r (n := n)) := by
  have hG : Measurable[(sampleFuture M r).prod (inferInstance : MeasurableSpace (Fin n → State))]
      (fun p : TupleSample M n => coSheS M r p.1.1) :=
    (coSheS_future_measurable M r).comp ((Measurable.of_comap_le le_rfl :
      Measurable[sampleFuture M r, GreensCDRP.noiseSigma M.probability M.noise r ⊤ (EReal.coe_lt_top r)]
        (Subtype.val : Sample M → Ω)).comp measurable_fst)
  apply hG.prodMk
  refine @Measurable.of_eval _ _ _ ((sampleFuture M r).prod inferInstance) _ _ fun i => ?_
  let F (p : TupleSample M n) : ShiftedSample M 0 × State :=
    (⟨p.1.1, (M.shift_zero p.1.1).symm ▸ p.1.2⟩, p.2 i)
  have hF : Measurable[(sampleFuture M r).prod inferInstance,
      MeasurableSpace.comap (fun z : ShiftedSample M 0 × State => (z.1.1, z.2))
        ((GreensCDRP.noiseSigma M.probability M.noise (r+0) ⊤ (EReal.coe_lt_top (r+0))).prod
          inferInstance)] F := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    have hm : Measurable[(sampleFuture M r).prod inferInstance,
        (GreensCDRP.noiseSigma M.probability M.noise r ⊤ (EReal.coe_lt_top r)).prod inferInstance]
        (fun p : TupleSample M n => (p.1.1, p.2 i)) :=
      ((Measurable.of_comap_le le_rfl :
        Measurable[sampleFuture M r, GreensCDRP.noiseSigma M.probability M.noise r ⊤ (EReal.coe_lt_top r)]
          (Subtype.val : Sample M → Ω)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Function.comp_def, F, add_zero] using hm.comap_le
  have he (p : TupleSample M n) : shiftSample M 0 (F p).1 = p.1 :=
    Subtype.ext (M.shift_zero p.1.1)
  simpa only [tupleJointS, Function.comp_def, jointS, he] using
    measurable_snd.comp ((fresh_joint_slab_measurable M r 0).comp hF)

private theorem tupleJointS_shift_law (M : SHEModel Ω) {n : ℕ} (r u : ℝ) (f : Fin n → State) :
    (sampleProbability M).map (fun ω => tupleWindowShift r u (tupleJointS M (r + u) (ω, f))) =
      (sampleProbability M).map (fun ω => tupleJointS M r (ω, f)) := by
  obtain ⟨hp, _, hpm, hshift⟩ := sample_probability_provider M
  obtain ⟨hq, _, hqm⟩ := hshift u
  let F (ω : Sample M) := tupleWindowShift r u (tupleJointS M (r + u) (ω, f))
  let G (ω : Sample M) := tupleJointS M r (ω, f)
  have hF : Measurable F := (measurable_tupleWindowShift _ _ _).comp
    ((tupleJointS_measurable M _ _).comp measurable_prodMk_right)
  have hG : Measurable G := (tupleJointS_measurable M _ _).comp measurable_prodMk_right
  have hs := shiftSample_measurePreserving M u
  have hlaw : (shiftedProbability M u).map (G ∘ shiftSample M u) =
      (sampleProbability M).map G :=
    (Measure.map_map hG hs.measurable).symm.trans (congrArg (Measure.map G) hs.map_eq)
  refine (PathLaws.subtype_readout_law_eq _ _ _ hp hq _ _ hpm hqm _ _ hF
    (hG.comp hs.measurable) (physical_solution_regular_ae_provider M)
    ((M.shiftPreserving u).quasiMeasurePreserving.ae (physical_solution_regular_ae_provider M)) ?_).trans hlaw
  filter_upwards [physical_solution_shift_covariance M u, green_shift_covariance_provider M u]
    with ω hphys hgreen
  intro h h'
  refine Prod.ext ?_ (funext fun i => ?_)
  · ext q
    exact (hgreen q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2).symm
  · ext q
    change Real.log (physicalSolution M (r + u) ⟨q.1.2.2.1 + u, _⟩ ω (f i).1 q.1.2.2.2).toReal -
        Real.log (physicalSolution M (r + u) ⟨q.1.1 + u, _⟩ ω (f i).1 q.1.2.1).toReal =
      Real.log (physicalSolution M r ⟨q.1.2.2.1, q.2.2⟩ (M.noiseShift u ω) (f i).1 q.1.2.2.2).toReal -
        Real.log (physicalSolution M r ⟨q.1.1, q.2.1⟩ (M.noiseShift u ω) (f i).1 q.1.2.1).toReal
    rw [hphys, hphys]

/-- Restricting a joint window equals restarting the entire tuple at the later cut, as in `pr:bfP3(a)`. -/
theorem tupleJointS_restart (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ] (r t : ℝ) (hrt : r ≤ t) :
    tupleRestrictST hrt ∘ tupleJointS M r =ᵐ[(sampleProbability M).prod μ]
      fun p => tupleJointS M t (p.1, tupleSols M r ⟨t, hrt⟩ p) := by
  rcases hrt.eq_or_lt with heq | hlt
  · subst t
    have hsol (p : TupleSample M n) : tupleSols M r ⟨r, hrt⟩ p = p.2 :=
      funext fun i => sols_initial M r p.1 (p.2 i)
    exact ae_of_all _ fun p => congrArg (fun f => tupleJointS M r (p.1, f)) (hsol p).symm
  let := (sample_probability_provider M).2.1
  have hbase : MeasurePreserving (fun p : TupleSample M n => p.1.1)
      ((sampleProbability M).prod μ) M.probability :=
    (⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩ :
      MeasurePreserving (Subtype.val : Sample M → Ω) (sampleProbability M) M.probability).comp
        measurePreserving_fst
  filter_upwards [hbase.quasiMeasurePreserving.ae (restart_provider M r t hlt)] with p hp
  exact Prod.ext rfl (funext fun i => hp.2 (p.2 i))

/-- Time translation preserves every future-window marginal of the stationary extension, as in `pr:bfP3(b)`. -/
theorem tuple_shift_preserving (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (u : ℝ) :
    ∀ r, (η.map (tupleTheta u)).map (tupleRestrictS r) = η.map (tupleRestrictS r) := by
  let := (sample_probability_provider M).2.1
  intro r
  have hm : Measurable (tupleTheta (n := n) u) := (continuous_tupleTheta n).measurable.comp
    (measurable_const.prodMk measurable_id : Measurable (fun p : TupleGamma n => (u, p)))
  let F := tupleWindowShift (n := n) r u ∘ tupleJointS M (r + u)
  have hF : Measurable F :=
    (measurable_tupleWindowShift _ _ _).comp (tupleJointS_measurable M _ _)
  rw [Measure.map_map (continuous_tupleRestrictS _ _).measurable hm, tupleRestrictS_theta,
    ← Measure.map_map (measurable_tupleWindowShift _ _ _) (continuous_tupleRestrictS _ _).measurable,
    hη, hη, Measure.map_map (measurable_tupleWindowShift _ _ _) (tupleJointS_measurable M _ _)]
  ext A hA
  rw [Measure.map_apply hF hA, Measure.map_apply (tupleJointS_measurable M _ _) hA,
    Measure.prod_apply_symm (hF hA), Measure.prod_apply_symm ((tupleJointS_measurable M _ _) hA)]
  apply lintegral_congr
  intro f
  have he := congrArg (fun ρ : Measure (TupleGammaS n r) => ρ A) (tupleJointS_shift_law M r u f)
  change ((sampleProbability M).map (F ∘ fun ω => (ω, f))) A =
    ((sampleProbability M).map (tupleJointS M r ∘ fun ω => (ω, f))) A at he
  simpa only [Measure.map_apply (hF.comp measurable_prodMk_right) hA,
    Measure.map_apply ((tupleJointS_measurable M _ _).comp measurable_prodMk_right) hA, Set.preimage_comp] using he

private theorem tuple_window_correlation (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (S T u : ℝ) (hST : S ≤ T) (hTU : T ≤ S + u)
    (a b : TupleGammaS n S → ℝ) (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ p, |a p| ≤ 1) (hbB : ∀ p, |b p| ≤ 1)
    (haPast : Measurable[(samplePast M T).prod inferInstance] (a ∘ tupleJointS M S)) :
    let Y := a ∘ tupleJointS M S
    let ψ := fun f => ∫ ω, b (tupleJointS M S (ω, f)) ∂sampleProbability M
    let X := tupleSols M (n := n) S ⟨T, hST⟩
    let K := tupleKernel M n T ⟨S + u, hTU⟩
    Integrable (fun γ => a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ))) η ∧
    (∀ f, Integrable ψ (K f)) ∧
    (∫ γ, a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ)) ∂η) =
      ∫ p, Y p * (∫ f, ψ f ∂K (X p)) ∂(sampleProbability M).prod μ := by
  let := (sample_probability_provider M).2.1
  let P := (sampleProbability M).prod μ
  let Y := a ∘ tupleJointS M S
  let U := S + u
  let hSU := hST.trans hTU
  let late := tupleSols M (n := n) S ⟨U, hSU⟩
  let B := b ∘ tupleWindowShift (n := n) S u
  let ψ (f : Fin n → State) := ∫ ω, b (tupleJointS M S (ω, f)) ∂sampleProbability M
  have hψ : Measurable ψ :=
    (hb.comp (tupleJointS_measurable M S n)).stronglyMeasurable.integral_prod_left'.measurable
  have hψB (f : Fin n → State) : |ψ f| ≤ 1 :=
    bounded_mean _ fun _ => hbB _
  have hYB (p : TupleSample M n) : |Y p| ≤ 1 := haB _
  let H (γ : TupleGammaS n S) := a γ * B (tupleRestrictST hSU γ)
  have hH : Measurable H := ha.mul
    ((hb.comp (measurable_tupleWindowShift _ _ _)).comp (continuous_tupleRestrictST n _).measurable)
  have hHB (p : TupleGammaS n S) : |H p| ≤ 1 := by
    rw [show |H p| = |a p| * |B (tupleRestrictST hSU p)| from abs_mul _ _]
    exact (mul_le_mul (haB _) (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hres := (continuous_tupleRestrictS n S).measurable
  have hpull : (∫ γ, H (tupleRestrictS S γ) ∂η) = ∫ p, H (tupleJointS M S p) ∂P :=
    (integral_map hres.aemeasurable hH.aestronglyMeasurable).symm.trans
      ((congrArg (fun ρ => ∫ γ, H γ ∂ρ) (hη S)).trans
        (integral_map (tupleJointS_measurable M S n).aemeasurable hH.aestronglyMeasurable))
  have hrestart : H ∘ tupleJointS M S =ᵐ[P]
      fun p => Y p * B (tupleJointS M U (p.1, late p)) := by
    filter_upwards [tupleJointS_restart M μ S U hSU] with p hp
    exact congrArg (fun v => Y p * B v) hp
  -- At U the restarted future and the earlier observation use disjoint noise.
  have hmono : samplePast M T ≤ samplePast M U :=
    MeasurableSpace.comap_mono (GreensCDRP.noiseSigma_mono M.probability M.noise _ _
      le_rfl (EReal.coe_le_coe_iff.mpr hTU))
  let Z (p : TupleSample M n) := (Y p, late p)
  have hZ : Measurable[(samplePast M U).prod inferInstance] Z :=
    (haPast.mono (sup_le_sup (MeasurableSpace.comap_mono hmono) le_rfl) le_rfl).prodMk
      (tupleSols_past M S U hSU)
  let F (p : Sample M × (ℝ × (Fin n → State))) :=
    max (-1) (min 1 p.2.1) * B (tupleJointS M U (p.1, p.2.2))
  have hF : Measurable[(sampleFuture M U).prod inferInstance] F :=
    (measurable_const.max (measurable_const.min measurable_snd.fst)).mul
      ((hb.comp (measurable_tupleWindowShift _ _ _)).comp
        ((tupleJointS_future M U n).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hfB (p : Sample M × (ℝ × (Fin n → State))) : |F p| ≤ 1 := by
    rw [show |F p| = |max (-1) (min 1 p.2.1)| * |B (tupleJointS M U (p.1, p.2.2))| from abs_mul _ _]
    have hclip : |max (-1) (min 1 p.2.1)| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact (mul_le_mul hclip (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hshift (g : Fin n → State) :
      (∫ ω, B (tupleJointS M U (ω, g)) ∂sampleProbability M) = ψ g := by
    have hleft : Measurable (fun ω => tupleWindowShift S u (tupleJointS M U (ω, g))) :=
      ((measurable_tupleWindowShift _ _ _).comp (tupleJointS_measurable M _ _)).comp measurable_prodMk_right
    have hright : Measurable (fun ω => tupleJointS M S (ω, g)) :=
      (tupleJointS_measurable M _ _).comp measurable_prodMk_right
    exact (integral_map hleft.aemeasurable hb.aestronglyMeasurable).symm.trans
      ((congrArg (fun ρ => ∫ γ, b γ ∂ρ) (tupleJointS_shift_law M S u g)).trans
        (integral_map hright.aemeasurable hb.aestronglyMeasurable))
  have hmean : (∫ p, Y p * B (tupleJointS M U (p.1, late p)) ∂P) =
      ∫ p, Y p * ψ (late p) ∂P := by
    have hcut := (sample_cut_mean M μ U Z hZ F hF ⟨1, hfB⟩).2.2
    have hclip (p : TupleSample M n) : max (-1) (min 1 (Y p)) = Y p :=
      by rw [min_eq_right (abs_le.mp (hYB p)).2, max_eq_right (abs_le.mp (hYB p)).1]
    simpa only [F, Z, hclip, integral_const_mul, hshift] using hcut
  -- At T the middle transition is integrated against a fresh sample.
  have htransition := tuple_transition_cut M μ S T U hST hTU Y haPast hYB ψ hψ hψB
  change Integrable (fun γ => H (tupleRestrictS S γ)) η ∧ _ ∧
    (∫ γ, H (tupleRestrictS S γ) ∂η) = _
  exact ⟨bounded_integrable _ (hH.comp hres) (fun _ => hHB _), htransition.2.1,
    hpull.trans ((integral_congr_ae hrestart).trans (hmean.trans htransition.2.2))⟩

private theorem tuple_elapsed_correlation (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (S T : ℝ) (hST : S ≤ T)
    (a b : TupleGammaS n S → ℝ) (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ p, |a p| ≤ 1) (hbB : ∀ p, |b p| ≤ 1)
    (haPast : Measurable[(samplePast M T).prod inferInstance] (a ∘ tupleJointS M S))
    (v : ℝ) (hv : 0 ≤ v) :
    let ψ (g : Fin n → State) := ∫ ω, b (tupleJointS M S (ω, g)) ∂sampleProbability M
    (∫ γ, a (tupleRestrictS S γ) *
      b (tupleRestrictS S (tupleTheta (v + (T - S)) γ)) ∂η) =
      ∫ p, a (tupleJointS M S p) *
        (∫ y, ψ y ∂tupleTimeKernel M n (Real.toNNReal v) (tupleSols M S ⟨T, hST⟩ p))
        ∂(sampleProbability M).prod μ := by
    have htu : T ≤ S + (v + (T - S)) := by linarith
    have he := (tuple_window_correlation M μ η hη S T (v + (T - S)) hST htu
      a b ha hb haB hbB haPast).2.2
    have ht : (⟨S + (v + (T - S)), htu⟩ : Ici T) =
        ⟨T + ((Real.toNNReal v : ℝ≥0) : ℝ), le_add_of_nonneg_right (Real.toNNReal v).2⟩ :=
      Subtype.ext (by change S + (v + (T - S)) = T + (Real.toNNReal v : ℝ); rw [Real.coe_toNNReal v hv]; ring)
    rw [ht] at he
    exact he.trans (integral_congr_ae (ae_of_all _ fun p =>
      congrArg (fun z : ℝ => a (tupleJointS M S p) * z)
        (congrArg (fun ρ => ∫ y, (∫ ω, b (tupleJointS M S (ω, y)) ∂sampleProbability M) ∂ρ)
          (tupleKernel_homogeneous M T (Real.toNNReal v) (tupleSols M S ⟨T, hST⟩ p)))))

private theorem measurable_kernel_response {X : Type*} [MeasurableSpace X]
    (K : ℝ≥0 → Kernel X X) (hK : Measurable (fun p : ℝ≥0 × X => K p.1 p.2))
    (ψ : X → ℝ) (hψ : Measurable ψ) :
    Measurable (fun p : ℝ × X => ∫ y, ψ y ∂K (Real.toNNReal p.1) p.2) := by
  let J : Kernel (ℝ × X) X := ⟨fun p => K (Real.toNNReal p.1) p.2,
      hK.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)⟩
  change Measurable (fun p : ℝ × X => ∫ y, ψ y ∂J p)
  exact hψ.stronglyMeasurable.integral_kernel.measurable

/-- The time-averaged correlation of bounded window observables factors under the ergodic tuple law, as in `pr:bfP3(b)`. -/
theorem tuple_window_time_mean (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S₀ : QuotientEvolution Ω)
    (hS₀ : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S₀ ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S₀ p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S₀ (μ.map continuousTupleClass))
    (η : Measure (TupleGamma n)) [IsProbabilityMeasure η]
    (hη : ∀ r, η.map (tupleRestrictS r) = ((sampleProbability M).prod μ).map (tupleJointS M r))
    (S T : ℝ) (hST : S ≤ T)
    (a b : TupleGammaS n S → ℝ) (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ p, |a p| ≤ 1) (hbB : ∀ p, |b p| ≤ 1)
    (haPast : Measurable[(samplePast M T).prod inferInstance] (a ∘ tupleJointS M S)) :
    let f (u : ℝ) := ∫ γ, a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ)) ∂η
    (∀ u, Integrable (fun γ => a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ))) η) ∧
    (∀ R : ℝ, 0 < R → IntegrableOn f (Icc 0 R)) ∧
    Tendsto (fun R : ℝ => R⁻¹ * ∫ u in Icc 0 R, f u) atTop
      (𝓝 ((∫ γ, a (tupleRestrictS S γ) ∂η) * ∫ γ, b (tupleRestrictS S γ) ∂η)) := by
  let := (sample_probability_provider M).2.1
  let : PolishSpace State := normalized_profile_polish.1
  let : BorelSpace State := ⟨rfl⟩
  let : PolishSpace (Fin n → State) := inferInstance
  let : BorelSpace (Fin n → State) := Pi.borelSpace
  let : MetricSpace (Fin n → State) := TopologicalSpace.metrizableSpaceMetric _
  let P := (sampleProbability M).prod μ
  let X := tupleSols M (n := n) S ⟨T, hST⟩
  let Y := a ∘ tupleJointS M S
  let K := tupleTimeKernel M n
  let ψ (f : Fin n → State) := ∫ ω, b (tupleJointS M S (ω, f)) ∂sampleProbability M
  have hψ : Measurable ψ :=
    (hb.comp (tupleJointS_measurable M S n)).stronglyMeasurable.integral_prod_left'.measurable
  have hψB (f : Fin n → State) : |ψ f| ≤ 1 := bounded_mean _ fun _ => hbB _
  have hK : IsStationaryMarkovSemigroup (⟨μ, inferInstance⟩ : ProbabilityMeasure (Fin n → State)) K :=
    tupleKernel_stationary M μ S₀ hS₀ hSm hμ
  obtain ⟨R, hR⟩ := tupleKernel_ergodic_path M μ S₀ hS₀ hSm hμ
  let f (u : ℝ) := ∫ γ, a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ)) ∂η
  have hres := (continuous_tupleRestrictS n S).measurable
  have hm : Measurable (fun p : ℝ × TupleGamma n =>
      a (tupleRestrictS S p.2) * b (tupleRestrictS S (tupleTheta p.1 p.2))) :=
    ((ha.comp hres).comp measurable_snd).mul ((hb.comp hres).comp (continuous_tupleTheta n).measurable)
  have hf : Measurable f := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hBd (u : ℝ) (γ : TupleGamma n) :
      |a (tupleRestrictS S γ) * b (tupleRestrictS S (tupleTheta u γ))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (haB _) (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfB (u : ℝ) : |f u| ≤ 1 := bounded_mean _ (hBd u)
  -- b560: the tuple kernel has the stationary path witness needed for the L² mean.
  have hψLp : MemLp ψ 2 μ :=
    MemLp.of_bound hψ.aestronglyMeasurable 1 (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hψB x))
  have hlim := (KPZErgodicity.General.Ergodic.kernel_mean_L2
    ⟨μ, inferInstance⟩ K hK R hR ψ hψLp).2.2
  have hX : MeasurePreserving X P μ :=
    stationary_tuple_sols_preserving M μ S₀ hS₀ hSm hμ S T hST
  let F (u : ℝ) (x : Fin n → State) := ∫ y, ψ y ∂K (Real.toNNReal u) x
  have hF : Measurable (Function.uncurry F) := measurable_kernel_response K hK.2.1 ψ hψ
  have hFB (u : ℝ) (x : Fin n → State) : |F u x| ≤ 1 := by
    let := hK.1 (Real.toNNReal u)
    exact bounded_mean (K (Real.toNNReal u) x) hψB
  obtain ⟨_, _, _, _, _, hweighted⟩ := weighted_time_mean P μ X hX Y
    (ha.comp (tupleJointS_measurable M S n)) (fun _ => haB _) F hF hFB (∫ x, ψ x ∂μ) hlim
  have hshift : Tendsto (fun R : PositiveRadius => (R : ℝ)⁻¹ *
      ∫ u in Icc 0 (R : ℝ), f (u + (T - S))) radiusAtTop
      (𝓝 ((∫ x, ψ x ∂μ) * ∫ p, Y p ∂P)) := by
    apply hweighted.congr
    intro R
    apply congrArg (fun x : ℝ => (R : ℝ)⁻¹ * x)
    exact setIntegral_congr_fun measurableSet_Icc (fun v hv => (tuple_elapsed_correlation M μ η hη S T hST
      a b ha hb haB hbB haPast v hv.1).symm)
  -- aux68: the fixed overlap disappears after dividing by the averaging radius.
  obtain ⟨_, hi, htime⟩ := time_mean_of_shift f hf hfB _ (sub_nonneg.mpr hST) _ hshift
  have hM (c : TupleGammaS n S → ℝ) (hc : Measurable c) :
      (∫ γ, c (tupleRestrictS S γ) ∂η) = ∫ p, c (tupleJointS M S p) ∂P :=
    (integral_map hres.aemeasurable hc.aestronglyMeasurable).symm.trans
      ((congrArg (fun ρ => ∫ γ, c γ ∂ρ) (hη S)).trans
        (integral_map (tupleJointS_measurable M S n).aemeasurable hc.aestronglyMeasurable))
  have hB : (∫ x, ψ x ∂μ) = ∫ γ, b (tupleRestrictS S γ) ∂η :=
    (integral_prod_symm _ (bounded_integrable P (hb.comp (tupleJointS_measurable M S n))
      (fun _ => hbB _))).symm.trans (hM b hb).symm
  have hA : (∫ p, Y p ∂P) = ∫ γ, a (tupleRestrictS S γ) ∂η := (hM a ha).symm
  rw [hB, hA] at htime
  refine ⟨fun u => bounded_integrable _ (hm.comp measurable_prodMk_left) (hBd u), hi, ?_⟩
  simpa only [mul_comm (∫ γ, b (tupleRestrictS S γ) ∂η) (∫ γ, a (tupleRestrictS S γ) ∂η)] using htime


end
end KPZErgodicity
