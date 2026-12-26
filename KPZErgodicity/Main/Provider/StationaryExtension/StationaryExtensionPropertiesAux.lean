module

public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
import KPZErgodicity.AppendixC.FieldCarriers
import KPZErgodicity.Main.Evolution.SHECocycleAux
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.InitialConditions.Provider.Semigroup
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Coordinates
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem isClosed_forall {Q A : Type*} [TopologicalSpace Q] {p : A → Q → Prop}
    (h : ∀ a, IsClosed {q | p a q}) : IsClosed {q | ∀ a, p a q} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private theorem measurableSet_positive_path {Q A : Type*} [TopologicalSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q] [TopologicalSpace A] [SigmaCompactSpace A]
    (f : Q → A → ℝ) (hQ : ∀ a, Continuous (fun q => f q a)) (hA : ∀ q, Continuous (f q)) :
    MeasurableSet {q | ∀ a, 0 < f q a} := by
  have heq : {q | ∀ a, 0 < f q a} =
      {q | ∀ n : ℕ, ∃ k : ℕ, ∀ a : compactCovering A n, 1 / (k + 1 : ℝ) ≤ f q a} := by
    ext q
    constructor
    · intro h n
      by_cases hne : (compactCovering A n).Nonempty
      · obtain ⟨a, _, ha⟩ :=
          (isCompact_compactCovering A n).exists_isMinOn hne (hA q).continuousOn
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (h a)
        exact ⟨k, fun b => hk.le.trans (ha b.2)⟩
      · exact ⟨0, fun a => (hne ⟨a, a.2⟩).elim⟩
    · intro h a
      obtain ⟨n, hn⟩ := exists_mem_compactCovering a
      obtain ⟨k, hk⟩ := h n
      exact lt_of_lt_of_le (by positivity) (hk ⟨a, hn⟩)
  rw [heq]
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  exact isClosed_iInter fun a => isClosed_le continuous_const (hQ a)

private def spatialInterval (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n

-- Continuity of the integrand also gives integrability on every compact spatial interval.
private theorem continuous_spatialIntegral {A : Type*} [TopologicalSpace A] {f : A → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    Continuous (fun a => ∫ z in spatialInterval n, f a z) := by
  simpa only [spatialInterval, intervalIntegral.integral_of_le
    (neg_le_self (Nat.cast_nonneg n)), integral_Icc_eq_integral_Ioc] using
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf (-(n : ℝ)) n :
      Continuous fun a => ∫ z in -(n : ℝ)..n, f a z)

private theorem spatial_aecover :
    AECover (volume : Measure ℝ) atTop spatialInterval :=
  aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

private theorem spatialIntegral_mono {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    (∀ n, IntegrableOn f (spatialInterval n)) ∧
      Monotone (fun n => ∫ z in spatialInterval n, f z) := by
  have hi (n : ℕ) : IntegrableOn f (spatialInterval n) := hc.integrableOn_Icc
  refine ⟨hi, ?_⟩
  intro i j hij
  exact setIntegral_mono_set (hi j) (ae_of_all _ hn)
    (ae_of_all _ (Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)))

private theorem measurableSet_recovery {Q A : Type*} [TopologicalSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q] [TopologicalSpace A] [SigmaCompactSpace A]
    (f : Q → A → ℝ → ℝ) (g : Q → A → ℝ)
    (hf : Continuous (fun p : (Q × A) × ℝ => f p.1.1 p.1.2 p.2))
    (hg : Continuous (Function.uncurry g)) :
    MeasurableSet {q | (∀ a z, 0 ≤ f q a z) ∧ ∀ a, Integrable (f q a) ∧ g q a = ∫ z, f q a z} := by
  have hd (n : ℕ) : Continuous (fun p : Q × A => ∫ z in spatialInterval n, f p.1 p.2 z) :=
    continuous_spatialIntegral hf n
  have hc (q : Q) (a : A) : Continuous (f q a) :=
    hf.comp ((continuous_const (y := (q, a))).prodMk continuous_id)
  have hcriterion : ∀ q, (∀ a z, 0 ≤ f q a z) →
      ((∀ a, Integrable (f q a) ∧ g q a = ∫ z, f q a z) ↔
        ∀ n k : ℕ, ∃ N : ℕ, ∀ (m : Ici N) (a : compactCovering A n),
          dist (g q a) (∫ z in spatialInterval m, f q a z) ≤ 1 / (k + 1 : ℝ)) := by
    intro q hnonneg
    constructor
    · intro h n k
      -- Dini's theorem makes the monotone integral approximation uniform on each compact.
      have hu := Monotone.tendstoUniformlyOn_of_forall_tendsto (isCompact_compactCovering A n)
        (fun m => ((hd m).comp (continuous_const.prodMk continuous_id)).continuousOn)
        (fun a _ => (spatialIntegral_mono (hc q a) (hnonneg a)).2)
        (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun a _ => (h a).2 ▸ spatial_aecover.integral_tendsto_of_countably_generated (h a).1)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hu _ (by positivity : 0 < 1 / (k + 1 : ℝ)))
      exact ⟨N, fun m a => (hN m m.2 a a.2).le⟩
    · intro h a
      obtain ⟨n, hn⟩ := exists_mem_compactCovering a
      have ht : Tendsto (fun m => ∫ z in spatialInterval m, f q a z) atTop (𝓝 (g q a)) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h n k
        refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
        rw [dist_comm]
        exact (hN ⟨m, hm⟩ ⟨a, hn⟩).trans_lt hk
      have hi := (spatialIntegral_mono (hc q a) (hnonneg a)).1
      have hnng := ae_of_all volume (hnonneg a)
      exact ⟨spatial_aecover.integrable_of_integral_tendsto_of_nonneg_ae _ hi hnng ht,
        (spatial_aecover.integral_eq_of_tendsto_of_nonneg_ae _ hnng hi ht).symm⟩
  have heq : {q | (∀ a z, 0 ≤ f q a z) ∧ ∀ a, Integrable (f q a) ∧ g q a = ∫ z, f q a z} =
      {q | (∀ a z, 0 ≤ f q a z) ∧ ∀ n k : ℕ, ∃ N : ℕ, ∀ (m : Ici N)
        (a : compactCovering A n), dist (g q a) (∫ z in spatialInterval m, f q a z) ≤
          1 / (k + 1 : ℝ)} := by
    ext q
    exact and_congr_right (hcriterion q)
  rw [heq, Set.ofPred_and]
  refine MeasurableSet.inter (IsClosed.measurableSet ?_) ?_
  · exact isClosed_forall fun a => isClosed_forall fun z =>
      isClosed_le continuous_const (hf.comp (by fun_prop :
        Continuous (fun q : Q => ((q, a), z))))
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun N => IsClosed.measurableSet (isClosed_iInter fun m =>
        isClosed_iInter fun a => ?_)
    exact isClosed_le ((hg.comp (continuous_id.prodMk continuous_const)).dist
      ((hd m).comp (continuous_id.prodMk continuous_const))) continuous_const

private noncomputable def windowProfile {S : ℝ} (q : GammaS S) (t : Ici S) (x : ℝ) : ℝ :=
  Real.exp (q.2 ⟨(t, 0, t, x), t.2, t.2⟩)

private theorem continuous_windowProfile (S : ℝ) :
    Continuous (fun p : (GammaS S × Ici S) × ℝ => windowProfile p.1.1 p.1.2 p.2) := by
  unfold windowProfile
  fun_prop

private noncomputable def gaussianWeightedProfile {S : ℝ} (q : GammaS S) (t : Ici S)
    (k : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-((1 / (k + 1 : ℝ)) * z ^ 2)) * windowProfile q t z

private theorem continuous_gaussianWeightedProfile (S : ℝ) (k : ℕ) :
    Continuous (fun p : (GammaS S × Ici S) × ℝ =>
      gaussianWeightedProfile p.1.1 p.1.2 k p.2) :=
  (by fun_prop : Continuous (fun p : (GammaS S × Ici S) × ℝ =>
    Real.exp (-((1 / (k + 1 : ℝ)) * p.2 ^ 2)))).mul (continuous_windowProfile S)

-- Bounds on the Gaussian coordinates over compact time intervals imply CICM membership.
private theorem windowProfile_mem_cicm {S : ℝ} {q : GammaS S} {t : Ici S}
    (h : ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, (∫ z in spatialInterval n, gaussianWeightedProfile q t k z) ≤ B) :
    windowProfile q t ∈ GreensCDRP.cicm := by
  have hc : Continuous (windowProfile q t) :=
    (continuous_windowProfile S).comp ((continuous_const (y := (q, t))).prodMk continuous_id)
  have hp (x : ℝ) : 0 < windowProfile q t x := Real.exp_pos _
  refine ⟨hc, hp, fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
  obtain ⟨B, hB⟩ := h k
  have hf : Continuous (fun z => Real.exp (-((1 / (k + 1 : ℝ)) * z ^ 2)) *
      windowProfile q t z) :=
    (continuous_gaussianWeightedProfile S k).comp ((continuous_const (y := (q, t))).prodMk continuous_id)
  have hn (z : ℝ) : 0 ≤ Real.exp (-((1 / (k + 1 : ℝ)) * z ^ 2)) * windowProfile q t z :=
    mul_nonneg (Real.exp_pos _).le (hp z).le
  have hi := spatial_aecover.integrable_of_integral_bounded_of_nonneg_ae (B : ℝ)
    (spatialIntegral_mono hf hn).1 (ae_of_all _ hn) (Eventually.of_forall hB)
  refine lt_of_le_of_lt (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal ?_))
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hn) |>.mpr hi).lt_top
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hk.le (sq_nonneg z)))) (hp z).le

private theorem windowProfile_jointS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (S : ℝ) (z : Sample M × State) (t : Ici S) :
    windowProfile (jointS M S z) t = (sols M S t z.1 z.2).1.1 := by
  funext x
  change Real.exp (bS M S z.1 z.2 ⟨(t, 0, t, x), t.2, t.2⟩) = _
  rw [← log_sols_eq_bS, Real.exp_log ((sols M S t z.1 z.2).1.2.2.1 x)]

-- Recovery on the window uses a common reference point (S, 0).
private abbrev RecoveryPoint (S : ℝ) := {p : ℝ × ℝ × ℝ // S < p.1 ∧ p.1 < p.2.1}

private noncomputable def windowRecoveryIntegrand {S : ℝ} (q : GammaS S)
    (p : RecoveryPoint S) (z : ℝ) : ℝ :=
  q.1 ⟨(p.1.1, z, p.1.2.1, p.1.2.2), p.2.1.le, p.2.2⟩ *
    Real.exp (q.2 ⟨(S, 0, p.1.1, z), le_rfl, p.2.1.le⟩)

private noncomputable def windowRecoveryValue {S : ℝ} (q : GammaS S) (p : RecoveryPoint S) : ℝ :=
  Real.exp (q.2 ⟨(S, 0, p.1.2.1, p.1.2.2), le_rfl, (p.2.1.trans p.2.2).le⟩)

-- CK composes the raw evolved initial profile with the later Green kernel on the same sample.
private theorem jointS_recovery_ae {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (S : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (hω : IsRegularSample M ω) (f : State) (p : RecoveryPoint S),
      Integrable (windowRecoveryIntegrand (jointS M S (⟨ω, hω⟩, f)) p) ∧
      windowRecoveryValue (jointS M S (⟨ω, hω⟩, f)) p =
        ∫ z, windowRecoveryIntegrand (jointS M S (⟨ω, hω⟩, f)) p z := by
  let := M.isProbability
  filter_upwards [physical_solution_integral_ae_provider M,
    GreensCDRP.Provider.superposition_semigroup Ω M.probability M.noise M.whiteNoise
      M.green M.rnField] with ω hi hCK
  rintro hω f ⟨⟨r, t, y⟩, hSr, hrt⟩
  let g := solutionProfile M S ⟨r, hSr.le⟩ ω f.1 ((hω S f.1).valid _)
  let d := (physicalSolution M S ⟨S, le_rfl⟩ ω f.1 0).toReal
  have hd : 0 < d := ((hω S f.1).valid ⟨S, le_rfl⟩).2.2.1 0
  -- Expand the intermediate density in the semigroup identity for the same initial state.
  let : IsLocallyFiniteMeasure (density f.1) :=
    IsLocallyFiniteMeasure.withDensity_ofReal f.1.2.1
  have hg (z : ℝ) : ENNReal.ofReal (g.1 z) =
      GreensCDRP.superposition (M.green ω) 1 S r z hSr (density f.1) := by
    change ENNReal.ofReal (physicalSolution M S ⟨r, hSr.le⟩ ω f.1 z).toReal = _
    rw [ENNReal.ofReal_toReal (((hω S f.1).valid _).1 z).2.ne, physicalSolution,
      dite_eq_left hSr]
  have hcompose : physicalSolution M r ⟨t, hrt.le⟩ ω g y =
      physicalSolution M S ⟨t, (hSr.trans hrt).le⟩ ω f.1 y := by
    have hgm : Measurable (fun z => ENNReal.ofReal (g.1 z)) := g.2.1.measurable.ennreal_ofReal
    simp only [physicalSolution, dite_eq_left hrt, dite_eq_left (hSr.trans hrt)]
    conv_lhs => unfold GreensCDRP.superposition
    rw [density, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hgm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [hg, Pi.mul_apply, mul_comm] using
      (hCK (density f.1) S 0 t y 1 r hSr hrt).1.symm
  -- The common reference value divides both sides of the raw physical integral.
  have hratio (z : ℝ) :
      windowRecoveryIntegrand (jointS M S (⟨ω, hω⟩, f)) ⟨(r, t, y), hSr, hrt⟩ z =
        (GreensCDRP.greenFunction (M.green ω) 1 r z t y hrt * g.1 z) / d := by
    change GreensCDRP.greenFunction (M.green ω) 1 r z t y hrt *
        Real.exp (Real.log (g.1 z) - Real.log d) = _
    rw [Real.exp_sub, Real.exp_log (g.2.2.1 z), Real.exp_log hd, mul_div_assoc]
  have hvalue :
      windowRecoveryValue (jointS M S (⟨ω, hω⟩, f)) ⟨(r, t, y), hSr, hrt⟩ =
        (physicalSolution M S ⟨t, (hSr.trans hrt).le⟩ ω f.1 y).toReal / d := by
    change Real.exp (Real.log (physicalSolution M S ⟨t, (hSr.trans hrt).le⟩ ω f.1 y).toReal -
      Real.log d) = _
    rw [Real.exp_sub, Real.exp_log (((hω S f.1).valid _).2.2.1 y), Real.exp_log hd]
  have hreal := hi r g t hrt y
  rw [funext hratio, hvalue]
  exact ⟨hreal.1.div_const d, by rw [integral_div, ← hcompose, hreal.2.2.2]⟩

/-- On each finite window the same restart gives the positive Green field, additive
logarithmic cocycle, integrable recovery, and normalized profile from `b379`,
`431`, `NEBus-tmp`, and `NEBus245`. The window law is transferred by `pr:bfP3`. -/
theorem stationary_extension_window_properties_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P] (ν : Measure Gamma)
    (hν : IsExtension M P ν) (S : ℝ) :
    ∀ᵐ γ ∂ν,
      (∀ u : US S, 0 < (restrictS S γ).1 u) ∧
      (∀ (r s t : Ici S) (x y z : ℝ),
        genericCocycle γ r x s y + genericCocycle γ s y t z = genericCocycle γ r x t z) ∧
      (∀ (s r : Ici S) (hr : S < (r : ℝ)) (x t y : ℝ) (hrt : (r : ℝ) < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) ∧
          Real.exp (genericCocycle γ s x t y) = ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
      ∀ t : Ici S, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1 := by
  let : LocallyCompactSpace (RecoveryPoint S) :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        p.2.1))).locallyCompactSpace
  let : LocallyCompactSpace (Ici S) := isClosed_Ici.locallyCompactSpace
  let positive : Set (GammaS S) := {q | ∀ u : US S, 0 < q.1 u}
  let cocycle : Set (GammaS S) := {q | ∀ (r s t : Ici S) (x y z : ℝ),
    q.2 ⟨(r, x, s, y), r.2, s.2⟩ + q.2 ⟨(s, y, t, z), s.2, t.2⟩ =
      q.2 ⟨(r, x, t, z), r.2, t.2⟩}
  let recovery : Set (GammaS S) := {q | (∀ p z, 0 ≤ windowRecoveryIntegrand q p z) ∧
    ∀ p, Integrable (windowRecoveryIntegrand q p) ∧
      windowRecoveryValue q p = ∫ z, windowRecoveryIntegrand q p z}
  let profiles : Set (GammaS S) := {q | ∀ j k : ℕ, ∃ B : ℕ, ∀ (n : ℕ)
    (t : compactCovering (Ici S) j), (∫ z in spatialInterval n, gaussianWeightedProfile q t k z) ≤ B}
  -- Each condition is measurable on the space of the same finite-window pair.
  have hpos : MeasurableSet positive :=
    measurableSet_positive_path (fun q : GammaS S => q.1) (fun _ => by fun_prop)
      (fun q => q.1.continuous)
  have hcoc : MeasurableSet cocycle := IsClosed.measurableSet <|
    isClosed_forall fun _ => isClosed_forall fun _ => isClosed_forall fun _ =>
      isClosed_forall fun _ => isClosed_forall fun _ => isClosed_forall fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have hrecov : MeasurableSet recovery :=
    measurableSet_recovery windowRecoveryIntegrand windowRecoveryValue
      (by unfold windowRecoveryIntegrand; fun_prop) (by unfold Function.uncurry windowRecoveryValue; fun_prop)
  have hprof : MeasurableSet profiles := by
    simp only [profiles, Set.ofPred_forall, Set.ofPred_exists]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n => IsClosed.measurableSet <|
        isClosed_iInter fun t => isClosed_le ?_ continuous_const
    exact (continuous_spatialIntegral (f := fun p z => gaussianWeightedProfile p.1 p.2 k z)
      (continuous_gaussianWeightedProfile S k) n).comp
      (continuous_id.prodMk (continuous_const (y := (t : Ici S))))
  let E := positive ∩ cocycle ∩ recovery ∩ profiles
  have hE : MeasurableSet E := ((hpos.inter hcoc).inter hrecov).inter hprof
  -- Use one Green sample and one initial state to verify all four window conditions.
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  have hbase := (GreensCDRP.isRnField_ae_positive Ω M.probability M.noise M.whiteNoise
    M.green M.rnField).and (jointS_recovery_ae M S)
  rw [← (sample_probability_provider M).2.2.1] at hbase
  have hsample := ae_of_ae_map (show AEMeasurable (Subtype.val : Sample M → Ω)
    (sampleProbability M) from measurable_subtype_coe.aemeasurable) hbase
  have hsrc : ∀ᵐ z ∂(sampleProbability M).prod P, jointS M S z ∈ E := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hsample] with z hz
    obtain ⟨hzpos, hzrec⟩ := hz
    have hp : jointS M S z ∈ positive := by
      intro u
      exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr u.2.2) _)
        (hzpos _ _ _ _ 1 u.2.2.le)
    have hgc : jointS M S z ∈ cocycle := by
      intro r s t x y w
      change bS M S z.1 z.2 _ + bS M S z.1 z.2 _ = bS M S z.1 z.2 _
      simp only [bS, ContinuousMap.coe_mk]
      ring
    have hgr : jointS M S z ∈ recovery :=
      ⟨fun p w => mul_nonneg (hp ⟨(p.1.1, w, p.1.2.1, p.1.2.2), p.2.1.le, p.2.2⟩).le
          (Real.exp_pos _).le, hzrec z.1.2 z.2⟩
    have hgp : jointS M S z ∈ profiles := by
      intro j k
      -- Gaussian integrals of the normalized physical profile are continuous in time.
      let a : ℝ := 1 / (k + 1 : ℝ)
      have ha : 0 < a := by positivity
      have hsol : Continuous (fun t : Ici S => sols M S t z.1 z.2) :=
        normalized_profile_polish.2.comp (z.1.2 S z.2.1).continuous
      have hgauss : Continuous (fun t : Ici S =>
          ∫ w, Real.exp (-(a * w ^ 2)) * (sols M S t z.1 z.2).1.1 w) :=
        (continuous_iff_le_induced.mpr (GreensCDRP.cicmTopology_le_induced_gauss ⟨a, ha⟩)).comp
          (continuous_subtype_val.comp hsol)
      obtain ⟨b, hb⟩ := (isCompact_compactCovering (Ici S) j).bddAbove_image hgauss.continuousOn
      obtain ⟨B, hB⟩ := exists_nat_gt b
      refine ⟨B, fun n t => le_trans ?_ ((hb (mem_image_of_mem _ t.2)).trans hB.le)⟩
      simp_rw [gaussianWeightedProfile, windowProfile_jointS]
      exact setIntegral_le_integral (GreensCDRP.integrable_cicm (sols M S t z.1 z.2).1 ha)
        (ae_of_all _ fun w => mul_nonneg (Real.exp_pos _).le
          ((sols M S t z.1 z.2).1.2.2.1 w).le)
    exact ⟨⟨⟨hp, hgc⟩, hgr⟩, hgp⟩
  -- Push forward the conull event by the restart and pull it back by restriction.
  have hfull : ∀ᵐ q ∂pS M P S, q ∈ E :=
    (ae_map_iff ((readouts_measurable_provider M).1 S).1.aemeasurable hE).mpr hsrc
  rw [← hν.2 S] at hfull
  filter_upwards [(ae_map_iff (continuous_restrictS S).measurable.aemeasurable hE).mp hfull]
    with γ hγ
  obtain ⟨⟨⟨hp, hc⟩, hr⟩, hg⟩ := hγ
  refine ⟨hp, hc, ?_, ?_⟩
  · intro s r hrS x t y hrt
    let p : RecoveryPoint S := ⟨(r, t, y), hrS, hrt⟩
    obtain ⟨hi, heq⟩ := hr.2 p
    -- The cocycle changes the reference point by a single factor throughout the integral.
    have hshift (v : Ici S) (w : ℝ) :
        genericCocycle γ s x S 0 + genericCocycle γ S 0 v w = genericCocycle γ s x v w :=
      hc s ⟨S, le_rfl⟩ v x 0 w
    let d := Real.exp (genericCocycle γ s x S 0)
    have hscale (z : ℝ) : genericRecoveryIntegrand γ s x r t y hrt z =
        d * windowRecoveryIntegrand (restrictS S γ) p z := by
      change genericGreen γ r z t y hrt * Real.exp (genericCocycle γ s x r z) =
        d * (genericGreen γ r z t y hrt * Real.exp (genericCocycle γ S 0 r z))
      rw [← hshift r z, Real.exp_add]
      ring
    rw [funext hscale]
    refine ⟨hi.const_mul d, ?_⟩
    rw [integral_const_mul, ← heq]
    change Real.exp (genericCocycle γ s x t y) = d * Real.exp (genericCocycle γ S 0 t y)
    rw [← hshift ⟨t, r.2.trans hrt.le⟩ y, Real.exp_add]
  · intro t
    obtain ⟨j, hj⟩ := exists_mem_compactCovering t
    have hmem : windowProfile (restrictS S γ) t ∈ GreensCDRP.cicm := by
      apply windowProfile_mem_cicm
      intro k
      obtain ⟨B, hB⟩ := hg j k
      exact ⟨B, fun n => hB n ⟨t, hj⟩⟩
    have hdiag : genericCocycle γ t 0 t 0 + genericCocycle γ t 0 t 0 =
        genericCocycle γ t 0 t 0 := hc t t t 0 0 0
    have hzero : genericCocycle γ t 0 t 0 = 0 := by linarith only [hdiag]
    exact ⟨hmem, by rw [genericProfile, hzero, Real.exp_zero]⟩

end KPZErgodicity

end
