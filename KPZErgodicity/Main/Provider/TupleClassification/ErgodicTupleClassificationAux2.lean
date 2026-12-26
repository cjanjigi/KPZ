module

public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux
public import KPZErgodicity.AppendixC.Provider.Extension.ExtensionErgodic
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreenLaw
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
public import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
public import PathLaws.Measure.ReadoutLaws
public import GreensCDRP.Noise.BandIndep
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClasses
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassCutLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.BusemannTupleClassLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleEvolution
public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import KPZErgodicity.Main.ScalarClassification.StationarySliceLift
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.AppendixC.FieldCarriers
public import KPZErgodicity.AppendixC.SlabFactorization
public import KPZErgodicity.AppendixC.TransitionKernels
public import KPZErgodicity.AppendixC.Provider.Extension.Restart
public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe
public import KPZErgodicity.Frozen.Main.ScalarClassification.BusemannRatioWindow
public import KPZErgodicity.Frozen.Main.ScalarClassification.PositiveStaticProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.ScalarRatioRestart
public import PathLaws.Measure.WeakLimitMapEquality
public import KPZErgodicity.Frozen.Main.ScalarClassification.StateContinuousProfile
public import KPZErgodicity.AppendixC.CompatibleWindows
public import PathLaws.Extension.Provider.KolmogorovExtension
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionPropertiesAux
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsGenericRatioWindow

@[expose] public section

namespace KPZErgodicity

section

open MeasureTheory ProbabilityTheory Filter Set
open AppendixC AppendixCExtension ErgodicTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A regular noise sample paired with the entire initialized tuple in pr:bfP3. -/
abbrev TupleSample (M : SHEModel Ω) (n : ℕ) := Sample M × (Fin n → State)

noncomputable abbrev tupleSols (M : SHEModel Ω) {n : ℕ} (r : ℝ) (t : Ici r)
    (p : TupleSample M n) (i : Fin n) : State := sols M r t p.1 (p.2 i)

@[instance_reducible] noncomputable def sampleBand (M : SHEModel Ω)
    (a b : EReal) (h : a < b) : MeasurableSpace (Sample M) :=
  (GreensCDRP.noiseSigma M.probability M.noise a b h).comap Subtype.val

noncomputable abbrev samplePast (M : SHEModel Ω) (t : ℝ) := sampleBand M ⊥ t (EReal.bot_lt_coe t)
noncomputable abbrev sampleFuture (M : SHEModel Ω) (t : ℝ) := sampleBand M t ⊤ (EReal.coe_lt_top t)

private theorem sampleBand_le (M : SHEModel Ω) (a b : EReal) (h : a < b) :
    sampleBand M a b h ≤ (inferInstance : MeasurableSpace (Sample M)) :=
  (MeasurableSpace.comap_mono (GreensCDRP.noiseSigma_le M.probability M.noise
    M.whiteNoise.1 a b h)).trans measurable_subtype_coe.comap_le

private theorem sample_cut_indep (M : SHEModel Ω) (t : ℝ) :
    Indep (samplePast M t) (sampleFuture M t) (sampleProbability M) := by
  let := M.isProbability
  exact PathLaws.indep_comap_measurePreserving
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)
    (⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩ :
      MeasurePreserving (Subtype.val : Sample M → Ω) (sampleProbability M) M.probability)
    (GreensCDRP.indep_noiseSigma_noiseSigma_top M.probability M.noise M.whiteNoise
      ⊥ t (EReal.bot_lt_coe t))

private theorem sample_product_cut_indep (M : SHEModel Ω) {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [IsProbabilityMeasure μ] (t : ℝ) :
    Indep ((samplePast M t).prod inferInstance)
      ((sampleFuture M t).comap (Prod.fst : Sample M × I → Sample M))
      ((sampleProbability M).prod μ) := by
  let := (sample_probability_provider M).2.1
  have hp := sampleBand_le M ⊥ t (EReal.bot_lt_coe t)
  have hf := sampleBand_le M t ⊤ (EReal.coe_lt_top t)
  have hind := PathLaws.indep_comap_measurePreserving hp hf
    (measurePreserving_fst (μ := sampleProbability M) (ν := μ)) (sample_cut_indep M t)
  have hl : (samplePast M t).comap (Prod.fst : Sample M × I → Sample M) ≤ (inferInstance : MeasurableSpace (Sample M × I)) :=
    (MeasurableSpace.comap_mono hp).trans measurable_fst.comap_le
  have hr : (sampleFuture M t).comap (Prod.fst : Sample M × I → Sample M) ≤ (inferInstance : MeasurableSpace (Sample M × I)) :=
    (MeasurableSpace.comap_mono hf).trans measurable_fst.comap_le
  unfold MeasurableSpace.prod
  rw [sup_comm]
  exact PathLaws.indep_sup_of_indep_sup_of_indep _ measurable_snd.comap_le hl hr
    (indep_of_indep_of_le_right (indepFun_prod measurable_id measurable_id).symm
      (MeasurableSpace.comap_sup.symm.le.trans (MeasurableSpace.comap_mono (sup_le hp hf)))) hind

/-- The initialized tuple at a cut is measurable with respect to the past noise and its initial data, as in `pr:bfP3(b)`. -/
theorem tupleSols_past (M : SHEModel Ω) {n : ℕ} (r t : ℝ) (h : r ≤ t) :
    Measurable[(samplePast M t).prod inferInstance] (tupleSols M (n := n) r ⟨t, h⟩) := by
  have hm : Measurable[sampleProductField M (earlyField M t)]
      (fun p : Sample M × State => sols M r ⟨t, h⟩ p.1 p.2) :=
    (joint_state_history_measurable M r t h).mono (history_le_sample_earlyField M r t) le_rfl
  refine @Measurable.of_eval _ _ _ ((samplePast M t).prod inferInstance) _ _ fun i => ?_
  have hp : Measurable[(samplePast M t).prod inferInstance, sampleProductField M (earlyField M t)]
      (fun p : TupleSample M n => (p.1, p.2 i)) := by
    apply Measurable.of_comap_le
    simp only [sampleProductField, earlyField, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    have hfst : Measurable[(samplePast M t).prod (inferInstance : MeasurableSpace (Fin n → State)),
        samplePast M t] (Prod.fst : TupleSample M n → Sample M) := measurable_fst
    refine sup_le ?_ ((measurable_pi_apply i).comp measurable_snd).comap_le
    exact (MeasurableSpace.comap_comp (f := Subtype.val) (g := Prod.fst)).symm.le.trans hfst.comap_le
  change Measurable[(samplePast M t).prod inferInstance] ((fun p : Sample M × State =>
    sols M r ⟨t, h⟩ p.1 p.2) ∘ (fun p : TupleSample M n => (p.1, p.2 i)))
  exact hm.comp hp

private theorem tupleSols_future (M : SHEModel Ω) {n : ℕ} (r t : ℝ) (h : r < t) :
    Measurable[(sampleFuture M r).prod inferInstance] (tupleSols M (n := n) r ⟨t, h.le⟩) := by
  refine @Measurable.of_eval _ _ _ ((sampleFuture M r).prod inferInstance) _ _ fun i => ?_
  let B := GreensCDRP.noiseSigma M.probability M.noise r t (EReal.coe_lt_coe_iff.mpr h)
  let : MeasurableSpace Ω := mΩ
  have hB : B.comap (Subtype.val : Sample M → Ω) ≤ sampleFuture M r :=
    MeasurableSpace.comap_mono (GreensCDRP.noiseSigma_mono M.probability M.noise _ _ le_rfl le_top)
  let G (p : TupleSample M n) : Sample M × State := (p.1, p.2 i)
  have hG : Measurable[(sampleFuture M r).prod inferInstance,
      sampleProductField M (B.prod inferInstance)] G := by
    apply Measurable.of_comap_le
    simp only [sampleProductField, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    have hl : (B.comap (Subtype.val : Sample M → Ω)).comap
        (Prod.fst : TupleSample M n → Sample M) ≤ (sampleFuture M r).prod inferInstance :=
      (MeasurableSpace.comap_mono hB).trans le_sup_left
    refine sup_le ?_ ((measurable_pi_apply i).comp measurable_snd).comap_le
    exact (MeasurableSpace.comap_comp (f := Subtype.val) (g := Prod.fst)).symm.le.trans hl
  change Measurable[(sampleFuture M r).prod inferInstance] ((fun p : Sample M × State =>
    sols M r ⟨t, h.le⟩ p.1 p.2) ∘ G)
  exact (middle_slab_sols_measurable M r t h).comp hG

private theorem joint_tupleSols (M : SHEModel Ω) (n : ℕ) (r : ℝ) :
    Measurable (fun (q : ℝ≥0 × TupleSample M n) =>
      tupleSols M r ⟨r + (q.1 : ℝ), le_add_of_nonneg_right q.1.2⟩ q.2) := by
  refine Measurable.of_eval fun i => ?_
  change Measurable ((fun q : ℝ≥0 × (Sample M × State) => sols M r
    ⟨r + (q.1 : ℝ), le_add_of_nonneg_right q.1.2⟩ q.2.1 q.2.2) ∘
      (fun q : ℝ≥0 × TupleSample M n => (q.1, q.2.1, q.2.2 i)))
  exact (measurable_sols M r).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)))

/-- Integrating a bounded future observable after a past-measurable restart factors over the independent future noise, as in `pr:bfP3(b)`. -/
theorem sample_cut_mean (M : SHEModel Ω)
    {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) [IsProbabilityMeasure μ] (t : ℝ)
    (Z : Sample M × I → J) (hZ : Measurable[(samplePast M t).prod inferInstance] Z)
    (F : Sample M × J → ℝ) (hF : Measurable[(sampleFuture M t).prod inferInstance] F)
    (hB : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    Integrable (fun p => F (p.1, Z p)) ((sampleProbability M).prod μ) ∧
    (∀ y, Integrable (fun ω => F (ω, y)) (sampleProbability M)) ∧
    (∫ p, F (p.1, Z p) ∂(sampleProbability M).prod μ) =
      ∫ p, (∫ ω, F (ω, Z p) ∂sampleProbability M) ∂(sampleProbability M).prod μ := by
  let := (sample_probability_provider M).2.1
  let P := (sampleProbability M).prod μ
  let mX : MeasurableSpace (Sample M × I) := inferInstance
  let A := (samplePast M t).prod (inferInstance : MeasurableSpace I)
  let B := (sampleFuture M t).comap (Prod.fst : Sample M × I → Sample M)
  let : MeasurableSpace (Sample M × I) := mX
  have hA : A ≤ (inferInstance : MeasurableSpace (Sample M × I)) := sup_le
    ((MeasurableSpace.comap_mono (sampleBand_le M _ _ _)).trans measurable_fst.comap_le)
    (measurable_snd : Measurable (Prod.snd : Sample M × I → I)).comap_le
  have hB' : B ≤ (inferInstance : MeasurableSpace (Sample M × I)) :=
    (MeasurableSpace.comap_mono (sampleBand_le M _ _ _)).trans measurable_fst.comap_le
  have hF' : Measurable[B.prod inferInstance] (fun p : (Sample M × I) × J => F (p.1.1, p.2)) :=
    hF.comp (((Measurable.of_comap_le le_rfl : Measurable[B, sampleFuture M t]
      (Prod.fst : Sample M × I → Sample M)).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hi, _, _, heq⟩ := PathLaws.integral_independent_readout P A B hA hB'
    (sample_product_cut_indep M μ t) Z hZ _ hF' ⟨hB.choose, fun p => hB.choose_spec (p.1.1, p.2)⟩
  have hm : Measurable F := hF.mono
    (sup_le_sup (MeasurableSpace.comap_mono (sampleBand_le M _ _ _)) le_rfl) le_rfl
  refine ⟨hi, fun y => ⟨(hm.comp measurable_prodMk_right).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun ω => hB.choose_spec (ω, y))⟩, ?_⟩
  rw [heq]
  have hinner (y : J) : (∫ p : Sample M × I, F (p.1, y) ∂P) =
      ∫ ω, F (ω, y) ∂sampleProbability M :=
    (integral_fun_fst (μ := sampleProbability M) (ν := μ) (fun ω => F (ω, y))).trans
      (by rw [probReal_univ, one_smul])
  simp_rw [hinner]
  exact integral_map (hZ.mono hA le_rfl).aemeasurable
    hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable

/-- A measurable bounded function is integrable for a finite measure, by `HasFiniteIntegral.of_bounded`. -/
theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ p, |f p| ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hC)⟩

/-- The integral of a bounded function under a probability measure has the same bound, by `norm_integral_le_of_norm_le_const`. -/
theorem bounded_mean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    {C : ℝ} (hC : ∀ p, |f p| ≤ C) : |∫ p, f p ∂μ| ≤ C := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all _ hC)

/-- A real indicator of one is bounded in absolute value by one, for the approximation in `pr:bfP3(b)`. -/
theorem abs_indicator_one {X : Type*} (A : Set X) (x : X) :
    |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  classical
  by_cases h : x ∈ A <;> simp [h]

noncomputable def tupleKernel (M : SHEModel Ω) (n : ℕ) (r : ℝ) (t : Ici r) :
    Kernel (Fin n → State) (Fin n → State) := by
  let := (sample_probability_provider M).2.1
  exact ⟨fun f => (sampleProbability M).map (fun ω => tupleSols M r t (ω, f)),
    PathLaws.measurable_readout_law (sampleProbability M) _
      ((measurable_tuple_sols_at M n r t).comp measurable_swap)⟩

/-- The tuple transition kernel is Markov because it is the law of a measurable solution, as in `pr:bfP3(b)`. -/
theorem tupleKernel_markov (M : SHEModel Ω) (n : ℕ) (r : ℝ) (t : Ici r) :
    IsMarkovKernel (tupleKernel M n r t) := by
  let := (sample_probability_provider M).2.1
  exact ⟨fun f => (Measure.isProbabilityMeasure_map_iff
    (((measurable_tuple_sols_at M n r t).comp (measurable_prodMk_right (y := f))).aemeasurable)).2
      (show IsProbabilityMeasure (sampleProbability M) from inferInstance)⟩

private theorem tupleKernel_mean (M : SHEModel Ω) {n : ℕ} (r : ℝ) (t : Ici r)
    (f : Fin n → State) (ψ : (Fin n → State) → ℝ) (hψ : Measurable ψ) :
    (∫ g, ψ g ∂tupleKernel M n r t f) =
      ∫ ω, ψ (tupleSols M r t (ω, f)) ∂sampleProbability M :=
  integral_map ((measurable_tuple_sols_at M n r t).comp (measurable_prodMk_right (y := f))).aemeasurable hψ.aestronglyMeasurable

/-- The tuple transition kernel depends only on elapsed time, by the shift law in `pr:bfP3(b)`. -/
theorem tupleKernel_homogeneous (M : SHEModel Ω) {n : ℕ} (r : ℝ)
    (d : ℝ≥0) (f : Fin n → State) :
    tupleKernel M n r ⟨r + (d : ℝ), le_add_of_nonneg_right d.2⟩ f =
      tupleKernel M n 0 ⟨(d : ℝ), d.2⟩ f := by
  obtain ⟨hp, _, hpm, hshift⟩ := sample_probability_provider M
  obtain ⟨hq, _, hqm⟩ := hshift r
  let F (ω : Sample M) := tupleSols M r ⟨r + (d : ℝ), le_add_of_nonneg_right d.2⟩ (ω, f)
  let G (ω : Sample M) := tupleSols M 0 ⟨(d : ℝ), d.2⟩ (ω, f)
  have hF : Measurable F := (measurable_tuple_sols_at M n r _).comp measurable_prodMk_right
  have hG : Measurable G := (measurable_tuple_sols_at M n 0 _).comp measurable_prodMk_right
  have hs := shiftSample_measurePreserving M r
  change (sampleProbability M).map F = (sampleProbability M).map G
  have hlaw : (shiftedProbability M r).map (G ∘ shiftSample M r) =
      (sampleProbability M).map G :=
    (Measure.map_map hG hs.measurable).symm.trans (congrArg (Measure.map G) hs.map_eq)
  refine (PathLaws.subtype_readout_law_eq _ _ _ hp hq _ _ hpm hqm _ _ hF
    (hG.comp hs.measurable) (physical_solution_regular_ae_provider M)
    ((M.shiftPreserving r).quasiMeasurePreserving.ae (physical_solution_regular_ae_provider M)) ?_).trans hlaw
  filter_upwards [sols_shift_covariance M r 0 ⟨(d : ℝ), d.2⟩] with ω hω
  intro h h'
  funext i
  change sols M r _ ⟨ω, h⟩ (f i) = sols M 0 _ ⟨M.noiseShift r ω, h'⟩ (f i)
  have hcongr (a b : ℝ) (hab : a = b) (u : Ici a) (v : Ici b) (huv : u.1 = v.1) :
      sols M a u ⟨ω, h⟩ (f i) = sols M b v ⟨ω, h⟩ (f i) := by
    subst b
    rw [Subtype.ext huv]
  exact (hcongr r (0 + r) (zero_add r).symm _ _ (add_comm r (d : ℝ))).trans (hω h h' (f i)).symm

-- The early observation and the restarted tuple share their history at T.
/-- A past observable and a later tuple transition factor through the entire tuple at the cut, as in `pr:bfP3(b)`. -/
theorem tuple_transition_cut (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S T U : ℝ) (hST : S ≤ T) (hTU : T ≤ U)
    (Y : TupleSample M n → ℝ) (hY : Measurable[(samplePast M T).prod inferInstance] Y)
    (hYB : ∀ p, |Y p| ≤ 1) (ψ : (Fin n → State) → ℝ) (hψ : Measurable ψ)
    (hψB : ∀ f, |ψ f| ≤ 1) :
    Integrable (fun p => Y p * ψ (tupleSols M S ⟨U, hST.trans hTU⟩ p))
      ((sampleProbability M).prod μ) ∧
    (∀ f, Integrable ψ (tupleKernel M n T ⟨U, hTU⟩ f)) ∧
    (∫ p, Y p * ψ (tupleSols M S ⟨U, hST.trans hTU⟩ p) ∂(sampleProbability M).prod μ) =
      ∫ p, Y p * (∫ f, ψ f ∂tupleKernel M n T ⟨U, hTU⟩ (tupleSols M S ⟨T, hST⟩ p))
        ∂(sampleProbability M).prod μ := by
  let := (sample_probability_provider M).2.1
  let P := (sampleProbability M).prod μ
  let Z (p : TupleSample M n) := (Y p, tupleSols M S ⟨T, hST⟩ p)
  let F (p : Sample M × (ℝ × (Fin n → State))) :=
    p.2.1 * ψ (tupleSols M T ⟨U, hTU⟩ (p.1, p.2.2))
  have hZ : Measurable[(samplePast M T).prod inferInstance] Z :=
    hY.prodMk (tupleSols_past M S T hST)
  have hlate : Measurable[(sampleFuture M T).prod inferInstance]
      (tupleSols M (n := n) T ⟨U, hTU⟩) := by
    rcases hTU.eq_or_lt with rfl | h
    · rw [show tupleSols M (n := n) T ⟨T, hTU⟩ = Prod.snd from
        funext fun p => funext fun i => sols_initial M T p.1 (p.2 i)]
      exact measurable_snd
    · exact tupleSols_future M T U h
  have hb (p : Sample M × (ℝ × (Fin n → State))) : |F p| ≤ |p.2.1| := by
    rw [show |F p| = |p.2.1| * |ψ (tupleSols M T ⟨U, hTU⟩ (p.1, p.2.2))| from abs_mul _ _]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hψB _) (abs_nonneg p.2.1)
  let F' (p : Sample M × (ℝ × (Fin n → State))) :=
    max (-1) (min 1 p.2.1) * ψ (tupleSols M T ⟨U, hTU⟩ (p.1, p.2.2))
  have hF' : Measurable[(sampleFuture M T).prod inferInstance] F' :=
    (measurable_const.max (measurable_const.min measurable_snd.fst)).mul
      (hψ.comp (hlate.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hF'B (p : Sample M × (ℝ × (Fin n → State))) : |F' p| ≤ 1 :=
    (hb (p.1, max (-1) (min 1 p.2.1), p.2.2)).trans
      (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hlift : MeasurePreserving (fun p : TupleSample M n => p.1.1) P M.probability :=
    (⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩ :
      MeasurePreserving (Subtype.val : Sample M → Ω) (sampleProbability M) M.probability).comp
      measurePreserving_fst
  have hrestart : (fun p => Y p * ψ (tupleSols M S ⟨U, hST.trans hTU⟩ p)) =ᵐ[P]
      (fun p => F' (p.1, Z p)) := by
    filter_upwards [hlift.quasiMeasurePreserving.ae (sols_restart_le M S T U hST hTU)] with p hp
    have hh := abs_le.mp (hYB p)
    simpa only [F', Z, min_eq_right hh.2, max_eq_right hh.1] using
      congrArg (fun f : Fin n → State => Y p * ψ f) (funext fun i => hp p.1.2 (p.2 i))
  obtain ⟨hi, _, heq⟩ := sample_cut_mean M μ T Z hZ F' hF' ⟨1, hF'B⟩
  let := tupleKernel_markov M n T ⟨U, hTU⟩
  refine ⟨hi.congr hrestart.symm, fun f => bounded_integrable _ hψ hψB, ?_⟩
  rw [integral_congr_ae hrestart, heq]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    have hh := abs_le.mp (hYB p)
    simp only [F', Z, min_eq_right hh.2, max_eq_right hh.1, integral_const_mul,
      tupleKernel_mean M T ⟨U, hTU⟩ _ ψ hψ]

private theorem tupleKernel_joint (M : SHEModel Ω) (n : ℕ) (r : ℝ) :
    Measurable (fun p : ℝ≥0 × (Fin n → State) =>
      tupleKernel M n r ⟨r + (p.1 : ℝ), le_add_of_nonneg_right p.1.2⟩ p.2) := by
  let := (sample_probability_provider M).2.1
  exact PathLaws.measurable_readout_law (sampleProbability M) _
    ((joint_tupleSols M n r).comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))

noncomputable abbrev tupleTimeKernel (M : SHEModel Ω) (n : ℕ) (d : ℝ≥0) :=
  tupleKernel M n 0 ⟨(d : ℝ), d.2⟩

private theorem tupleKernel_zero (M : SHEModel Ω) {n : ℕ} (f : Fin n → State) :
    tupleTimeKernel M n 0 f = Measure.dirac f := by
  let := (sample_probability_provider M).2.1
  change (sampleProbability M).map (fun ω => tupleSols M 0 ⟨0, le_rfl⟩ (ω, f)) = _
  rw [show (fun ω : Sample M => tupleSols M 0 ⟨0, le_rfl⟩ (ω, f)) = fun _ => f from
    funext fun ω => funext fun i => sols_initial M 0 ω (f i)]
  simp only [Measure.map_const, measure_univ, one_smul]

private theorem tupleKernel_continuous (M : SHEModel Ω) {n : ℕ}
    (b : (Fin n → State) →ᵇ ℝ) (f : Fin n → State) :
    Tendsto (fun d : ℝ≥0 => ∫ g, b g ∂tupleTimeKernel M n d f)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (b f)) := by
  let := (sample_probability_provider M).2.1
  let : PolishSpace State := normalized_profile_polish.1
  let : BorelSpace State := ⟨rfl⟩
  let : BorelSpace (Fin n → State) := Pi.borelSpace
  simp_rw [tupleKernel_mean M 0 _ f b b.continuous.measurable]
  let F (d : ℝ≥0) (ω : Sample M) := b (tupleSols M 0 ⟨(d : ℝ), d.2⟩ (ω, f))
  let L := nhdsWithin (0 : ℝ≥0) (Ioi 0)
  have hc (ω : Sample M) : Continuous (fun d => F d ω) :=
    b.continuous.comp (continuous_pi fun i => continuous_sols M 0 ω (f i))
  have hlim (ω : Sample M) : Tendsto (fun d => F d ω) L (𝓝 (b f)) := by
    have he : F 0 ω = b f := congrArg b (funext fun i => sols_initial M 0 ω (f i))
    rw [← he]
    exact ((hc ω).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun d => ∫ ω, F d ω ∂sampleProbability M) L (𝓝 (b f))
  simpa only [integral_const, probReal_univ, one_smul] using
    tendsto_integral_filter_of_dominated_convergence (μ := sampleProbability M) (l := L)
      (F := F) (fun _ => ‖b‖)
      (Eventually.of_forall fun d => (b.continuous.measurable.comp
        ((measurable_tuple_sols_at M n 0 ⟨(d : ℝ), d.2⟩).comp measurable_prodMk_right)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => b.norm_coe_le_norm _)
      (integrable_const _) (ae_of_all _ hlim)

private theorem tupleKernel_comp_real (M : SHEModel Ω) {n : ℕ} (s t : ℝ≥0) (f : Fin n → State)
    (A : Set (Fin n → State)) (hA : MeasurableSet A) :
    (tupleTimeKernel M n (s + t) f).real A =
      ∫ g, (tupleTimeKernel M n t g).real A ∂tupleTimeKernel M n s f := by
  let := (sample_probability_provider M).2.1
  classical
  let ψ := A.indicator fun _ => (1 : ℝ)
  have hψ : Measurable ψ := measurable_const.indicator hA
  let X (u : ℝ≥0) (ω : Sample M) := tupleSols M 0 ⟨(u : ℝ), u.2⟩ (ω, f)
  have hX (u : ℝ≥0) : Measurable (X u) :=
    (measurable_tuple_sols_at M n 0 _).comp measurable_prodMk_right
  let : IsProbabilityMeasure (Measure.dirac f) := Measure.dirac.isProbabilityMeasure
  have hc := (tuple_transition_cut M (.dirac f) 0 s (s + t) s.2
    (le_add_of_nonneg_right t.2) (fun _ => 1) measurable_const (fun _ => by simp)
    ψ hψ (abs_indicator_one A)).2.2
  simp only [one_mul, tupleKernel_homogeneous] at hc
  have ht (g : Fin n → State) :
      (∫ y, ψ y ∂tupleTimeKernel M n t g) = (tupleTimeKernel M n t g).real A :=
    integral_indicator_one hA
  simp_rw [ht] at hc
  let G (g : Fin n → State) := (tupleTimeKernel M n t g).real A
  have hG : Measurable G := ((tupleTimeKernel M n t).measurable_coe hA).ennreal_toReal
  calc
    _ = (∫ ω, ψ (X (s + t) ω) ∂sampleProbability M) :=
      (PathLaws.readout_law_real _ _ (hX _) A hA).2
    _ = ∫ p : TupleSample M n, ψ (tupleSols M 0 ⟨(s : ℝ) + t, add_nonneg s.2 t.2⟩ p)
          ∂(sampleProbability M).prod (.dirac f) := by
      rw [Measure.prod_dirac]
      have hmeas : Measurable (fun p : TupleSample M n =>
          ψ (tupleSols M 0 ⟨(s : ℝ) + t, add_nonneg s.2 t.2⟩ p)) :=
        hψ.comp (measurable_tuple_sols_at M n 0 _)
      exact (integral_map measurable_prodMk_right.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ p : TupleSample M n, G (tupleSols M 0 ⟨(s : ℝ), s.2⟩ p)
          ∂(sampleProbability M).prod (.dirac f) := hc
    _ = ∫ ω, G (X s ω) ∂sampleProbability M := by
      rw [Measure.prod_dirac]
      have hmeas : Measurable (fun p : TupleSample M n => G (tupleSols M 0 ⟨(s : ℝ), s.2⟩ p)) :=
        hG.comp (measurable_tuple_sols_at M n 0 _)
      exact integral_map measurable_prodMk_right.aemeasurable hmeas.aestronglyMeasurable
    _ = _ := (integral_map (hX s).aemeasurable hG.aestronglyMeasurable).symm

/-- The joint law of the initial tuple and its evolution is the kernel product, as in `pr:bfP3(b)`. -/
theorem tupleKernel_pair (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ] (r : ℝ) (t : Ici r) :
    ((sampleProbability M).prod μ).map (fun p => (p.2, tupleSols M r t p)) =
      μ ⊗ₘ tupleKernel M n r t := by
  let := (sample_probability_provider M).2.1
  let := tupleKernel_markov M n r t
  have hF : Measurable (fun p : TupleSample M n => (p.2, tupleSols M r t p)) :=
    measurable_snd.prodMk (measurable_tuple_sols_at M n r t)
  ext A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply_symm (hF hA), Measure.compProd_apply hA]
  apply lintegral_congr
  intro f
  exact (Measure.map_apply ((measurable_tuple_sols_at M n r t).comp measurable_prodMk_right)
    (measurable_prodMk_left hA)).symm

/-- The tuple transition kernel preserves the stationary initial law, as in `pr:bfP3(b)`. -/
theorem tupleKernel_stationary (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass)) :
    IsStationaryMarkovSemigroup (⟨μ, inferInstance⟩ : ProbabilityMeasure (Fin n → State))
      (tupleTimeKernel M n) := by
  let := (sample_probability_provider M).2.1
  let : ∀ t, IsMarkovKernel (tupleTimeKernel M n t) :=
    fun t => tupleKernel_markov M n 0 _
  refine ⟨inferInstance, ?_, tupleKernel_zero M, ?_, ?_, ?_⟩
  · simpa only [zero_add] using tupleKernel_joint M n 0
  · intro s t f A hA
    exact ⟨bounded_integrable _ ((tupleTimeKernel M n t).measurable_coe hA).ennreal_toReal
      (fun g => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one),
      tupleKernel_comp_real M s t f A hA⟩
  · intro t A hA
    have hm := (measurable_tuple_sols_at M n 0 ⟨(t : ℝ), t.2⟩)
    have hstat : ((sampleProbability M).prod μ).map (tupleSols M 0 ⟨(t : ℝ), t.2⟩) = μ := by
      rcases eq_or_lt_of_le t.2 with ht | ht
      · have hzero : t = 0 := Subtype.ext ht.symm
        subst t
        change Measure.map (tupleSols M 0 ⟨0, le_rfl⟩) ((sampleProbability M).prod μ) = μ
        rw [show tupleSols M (n := n) 0 ⟨0, le_rfl⟩ = Prod.snd from
          funext fun p => funext fun i => sols_initial M 0 p.1 (p.2 i)]
        exact measurePreserving_snd.map_eq
      · exact stationary_tuple_sols_marginal M S hS hSm μ hμ 0 t ht
    have hcoe := ((tupleTimeKernel M n t).measurable_coe hA)
    change Integrable (fun f => (tupleTimeKernel M n t f).real A) μ ∧ _
    refine ⟨bounded_integrable μ hcoe.ennreal_toReal (fun g => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one), ?_⟩
    change (∫ f, (tupleTimeKernel M n t f A).toReal ∂μ) = (μ A).toReal
    rw [integral_toReal hcoe.aemeasurable (ae_of_all _ fun f => measure_lt_top _ _)]
    conv_rhs => rw [← hstat, Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA)]
    congr 1
    apply lintegral_congr
    intro f
    exact Measure.map_apply (hm.comp measurable_prodMk_right) hA
  · intro b f
    let : PolishSpace State := normalized_profile_polish.1
    let : BorelSpace State := ⟨rfl⟩
    let : BorelSpace (Fin n → State) := Pi.borelSpace
    exact ⟨fun t => b.integrable _, tupleKernel_continuous M b f⟩


end
end KPZErgodicity
