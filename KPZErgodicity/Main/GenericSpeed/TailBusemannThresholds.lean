module

public import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
public import KPZErgodicity.Main.GenericSpeed.TailBusemannThresholdsAux
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedCutoff
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericUpperSpeedEvent
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import KPZErgodicity.Main.GreenReconstruction.SignedSideLimit
import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimitFixedSlope
import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing
import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
import HermiteSobolev.Space.DualBorel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

universe u

private abbrev PhysicalGreen := C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)

private noncomputable def physicalGreen (z : GreensCDRP.NormalizedGreenFunction) : PhysicalGreen :=
  GreensCDRP.sheGreen z 1

private theorem strictTime_open : IsOpen GreensCDRP.strictTimeOrderedQuadruples :=
  isOpen_lt (by fun_prop) (by fun_prop)

-- Disintegrate the canonical law along its Green field and fixed-slope readout.
private theorem ae_readout_fiber {T : Type*} [MeasurableSpace T] [MeasurableEq T]
    (μ : Measure HermiteSobolev.HDual) [IsProbabilityMeasure μ]
    (f : HermiteSobolev.HDual → T) (hf : Measurable f)
    {p : HermiteSobolev.HDual → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ g ∂μ.map f, ∃ ω, g = f ω ∧ p ω := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let K := condDistrib id f μ
  have hjoint := compProd_map_condDistrib (μ := μ) hf.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ q ∂(μ.map f ⊗ₘ K), q.1 = f q.2 := by
    change ∀ᵐ q ∂(μ.map f ⊗ₘ condDistrib id f μ), q.1 = f q.2
    rw [hjoint]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd))).mpr
    exact Eventually.of_forall fun _ => rfl
  have hgood : ∀ᵐ q ∂(μ.map f ⊗ₘ K), p q.2 := by
    change ∀ᵐ q ∂(μ.map f ⊗ₘ condDistrib id f μ), p q.2
    rw [hjoint]
    obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
    have hg : ∀ᵐ q ∂μ.map (fun ω => (f ω, id ω)), q.2 ∉ N :=
      (ae_map_iff (hf.prodMk measurable_id).aemeasurable (measurable_snd hNm).compl).mpr
        (compl_mem_ae_iff.mpr hN)
    exact hg.mono fun q hq => not_not.mp (fun hn => hq (hNsub hn))
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with g hg
  obtain ⟨ω, hω⟩ := hg.exists
  exact ⟨ω, hω⟩

private theorem ray_eventually_close
    {γ : AppendixCExtension.Gamma} {z : GreensCDRP.NormalizedGreenFunction}
    (hg : γ.1 = physicalGreen z) {b : SignedCocycle} {lam : equalSignDomain b}
    (hp : is_point_busemann_limit z b lam) {t x : ℝ}
    (r : ℕ → GenericRatioTime γ t t 0) (hr : Tendsto (fun n => (r n).1) atTop atBot)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (mu : ℝ), |lam.1 - mu| < δ →
      ∀ᶠ n in atTop, |genericPointRatio γ t x t 0 (r n) (-mu * (r n).1) -
        Real.exp (b lam.1 .minus ((t,0),(t,x)))| < η := by
  let C := |t| + |x| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨R, δ, hR, hδ, hlimit⟩ := hp C η hC hη
  refine ⟨δ, hδ, fun mu hmu => ?_⟩
  filter_upwards [hr.eventually (eventually_le_atBot R)] with n hn
  have hnt : (r n).1 ≠ 0 := (hn.trans_lt hR).ne
  have hslope : |(-mu * (r n).1) / (r n).1 + lam.1| < δ := by
    rw [mul_div_cancel_right₀ _ hnt, neg_add_eq_sub]
    exact hmu
  have hbox : ((t, 0), (t, x)) ∈ ratioEndpointBox C := by
    change |t| ≤ C ∧ |(0 : ℝ)| ≤ C ∧ |t| ≤ C ∧ |x| ≤ C
    have ht := abs_nonneg t
    have hx := abs_nonneg x
    simp only [abs_zero]
    exact ⟨by dsimp [C]; linarith, hC.le, by dsimp [C]; linarith, by dsimp [C]; linarith⟩
  obtain ⟨v, ⟨_, _, _, rfl⟩, hv⟩ := hlimit _ hn _ hslope _ hbox
  rw [genericPointRatio, genericGreen, genericGreen, hg]
  exact hv

private theorem ray_limit
    {γ : AppendixCExtension.Gamma} {z : GreensCDRP.NormalizedGreenFunction}
    (hg : γ.1 = physicalGreen z) {b : SignedCocycle} {lam : equalSignDomain b}
    (hp : is_point_busemann_limit z b lam) {t x : ℝ}
    (r : ℕ → GenericRatioTime γ t t 0) (hr : Tendsto (fun n => (r n).1) atTop atBot) :
    Tendsto (fun n => genericPointRatio γ t x t 0 (r n) (-lam.1 * (r n).1))
      atTop (𝓝 (Real.exp (b lam.1 .minus ((t,0),(t,x))))) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, h⟩ := ray_eventually_close (x := x) hg hp r hr hη
  simpa only [Real.dist_eq] using h lam.1 (by simpa only [sub_self, abs_zero] using hδ)

private theorem tail_ambient_measurable {G : Set C(ℝ, ℝ)}
    (hG : @MeasurableSet _ genericPathTail G) : MeasurableSet G := by
  have hs : @MeasurableSet _ (genericPathPast (-1)) G :=
    (iInf_le (fun a : {r : ℝ // r < 0} => genericPathPast a.1) ⟨-1, neg_lt_zero.mpr zero_lt_one⟩) G hG
  exact (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _).comap_le G hs

private theorem wholePath_measurable (t : ℝ) : Measurable (genericWholePath t) :=
  ContinuousMap.measurable_iff_eval.mpr fun r =>
    ContinuousMap.measurable_eval (⟨min r t, min_le_right r t⟩ : Set.Iic t)

private theorem speed_cutoffs_eventually (r : ℕ → BackwardPolymerTime 0)
    (hr : Tendsto (fun n => (r n).1) atTop atBot) {lam eps : ℝ} (heps : 0 < eps) :
    (∀ X ∈ genericLowerSpeedEvent lam, ∀ᶠ n in atTop, X (r n).1 ≤ -(lam + eps) * (r n).1) ∧
    (∀ X ∈ genericUpperSpeedEvent lam, ∀ᶠ n in atTop, -(lam - eps) * (r n).1 ≤ X (r n).1) := by
  have ht : Tendsto r atTop (backwardPolymerTimeFilter 0) := tendsto_comap_iff.mpr hr
  have hlo : ((-(lam + eps) : ℝ) : EReal) < -(lam : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
  have hup : -(lam : EReal) < ((-(lam - eps) : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
  constructor
  · intro X hX
    have h := eventually_lt_of_lt_liminf (hlo.trans_le hX)
    filter_upwards [ht.eventually h] with n hn
    exact (le_div_iff_of_neg (r n).2.2).mp (EReal.coe_lt_coe_iff.mp hn).le
  · intro X hX
    have h := eventually_lt_of_limsup_lt (hX.trans_lt hup)
    filter_upwards [ht.eventually h] with n hn
    exact (div_le_iff_of_neg (r n).2.2).mp (EReal.coe_lt_coe_iff.mp hn).le

private theorem upper_cutoff_limit (Q : ProbabilityMeasure C(ℝ, ℝ)) {lam eps : ℝ}
    (hG : MeasurableSet (genericUpperSpeedEvent lam)) (heps : 0 < eps)
    (r : ℕ → BackwardPolymerTime 0) (hr : Tendsto (fun n => (r n).1) atTop atBot) :
    Tendsto (fun n => Q.toMeasure.real
      (genericUpperSpeedEvent lam ∩ {X | -(lam - eps) * (r n).1 ≤ X (r n).1}))
      atTop (𝓝 (Q.toMeasure.real (genericUpperSpeedEvent lam))) := by
  let G := genericUpperSpeedEvent lam
  let H : ℕ → Set C(ℝ, ℝ) := fun n => G ∩ {X | -(lam - eps) * (r n).1 ≤ X (r n).1}
  have hH (n : ℕ) : MeasurableSet (H n) :=
    hG.inter (measurableSet_le measurable_const (ContinuousMap.measurable_eval _))
  suffices h : Tendsto (fun n => ∫ X, (H n).indicator (fun _ => (1 : ℝ)) X ∂Q.toMeasure)
      atTop (𝓝 (∫ X, G.indicator (fun _ => (1 : ℝ)) X ∂Q.toMeasure)) by
    have hInt (D : Set C(ℝ, ℝ)) (hD : MeasurableSet D) :
        (∫ X, D.indicator (fun _ => (1 : ℝ)) X ∂Q.toMeasure) = Q.toMeasure.real D :=
      integral_indicator_one hD
    rw [hInt G hG] at h
    exact h.congr fun n => hInt (H n) (hH n)
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => (H n).indicator (fun _ => (1 : ℝ)))
    (f := G.indicator (fun _ => (1 : ℝ))) (fun _ => 1)
  · exact fun n => (measurable_const.indicator (hH n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro X
    by_cases h : X ∈ H n
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]; simp
  · apply Eventually.of_forall
    intro X
    apply tendsto_const_nhds.congr'
    by_cases hX : X ∈ G
    · filter_upwards [(speed_cutoffs_eventually r hr heps).2 X hX] with n hn
      have hXn : X ∈ H n := ⟨hX, hn⟩
      simp [hXn, hX]
    · exact Eventually.of_forall fun n => by
        have hXn : X ∉ H n := fun hn => hX hn.1
        simp [hXn, hX]

private theorem tendsto_tail_integral_of_L1 {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {G : Set A} {f : ℕ → A → ℝ} {L : A → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hL : Integrable L μ)
    (hconv : Tendsto (fun n => ∫ a, |f n a - L a| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a in G, f n a ∂μ) atTop (𝓝 (∫ a in G, L a ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hconv
  intro n
  rw [Real.dist_eq, ← integral_sub (hf n).integrableOn hL.integrableOn]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral ((hf n).sub hL).norm
    (Eventually.of_forall fun _ => norm_nonneg _))

set_option linter.unusedVariables false in
/--
The four tail comparisons in `fofofo` and `b<bla`, including the spatial
reflections used in `conf4` and `conf5`. The explicit prerequisites are
generic_speed_cutoff_inequality_provider (KM-PROVE-MAIN-CUTOFF-INEQUALITY),
generic_speed_cutoff_probability_limit_provider (KM-PROVE-MAIN-CUTOFF-LIMIT),
generic_ratio_martingale_convergence_provider (KM-PROVE-MAIN-GENERIC-RATIO),
generic_polymer_tail_harmonic_provider (KM-PROVE-MAIN-GENERIC-HARMONIC),
stationary_extension_green_marginal (KM-PROVE-MAIN-GREEN-MARGINAL),
generic_speed_events_tail_measurable_provider (KM-PROVE-MAIN-SPEED-TAIL-MEAS),
and stationary_extension_properties_provider (KM-PROVE-MAIN-EXTENSION).
-/
theorem generic_speed_tail_busemann_bounds_of_deps
    (h_generic_speed_cutoff_inequality_provider : ∀
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x lam : ℝ), x < 0 → ∀ eps : ℚ, 0 < eps →
          ∀ r : GenericRatioTime γ t t 0,
            Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
            genericPointRatio γ t x t 0 r (-(lam + (eps : ℝ)) * r.1) *
                (genericWholeLaw t (Q t 0)).toMeasure.real
                  (genericLowerSpeedCutoff lam (eps : ℝ) r.1) ≤
              (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) ∧
            (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
              Real.exp (genericCocycle γ t 0 t x))
    (h_generic_speed_cutoff_probability_limit_provider : ∀
    (Q : ProbabilityMeasure C(ℝ, ℝ)) (lam : ℝ) (eps : ℚ) (heps : 0 < eps),
    Tendsto (fun r : ℝ => Q.toMeasure.real (genericLowerSpeedCutoff lam (eps : ℝ) r))
      atBot (𝓝 (Q.toMeasure.real (genericLowerSpeedEvent lam))))
    (h_generic_ratio_martingale_convergence_provider : ∀
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ s x t y : ℝ,
          (∀ r : GenericRatioTime γ s t y,
            Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) ∧
          (∀ q r : GenericRatioTime γ s t y, q.1 ≤ r.1 →
            (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
              genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
                genericRatioMartingale γ s x t y q) ∧
          ∃ L : BackwardPolymerPath t → ℝ,
            Integrable L (Q t y).toMeasure ∧
            (∀ᵐ X ∂(Q t y).toMeasure,
              Tendsto (fun r => genericRatioMartingale γ s x t y r X)
                (genericRatioTimeFilter γ s t y) (𝓝 (L X))) ∧
            (∀ r : GenericRatioTime γ s t y,
              Integrable (fun X => |genericRatioMartingale γ s x t y r X - L X|)
                (Q t y).toMeasure) ∧
            Tendsto (fun r => ∫ X, |genericRatioMartingale γ s x t y r X - L X|
              ∂(Q t y).toMeasure) (genericRatioTimeFilter γ s t y) (𝓝 0))
    (h_generic_polymer_tail_harmonic_provider : ∀
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
          ∀ (s t y : ℝ) (hst : s < t),
            Integrable (genericTailIntegrand γ Q G s t hst y) volume ∧
            (genericWholeLaw t (Q t y)).toMeasure.real G =
              ∫ x, genericTailIntegrand γ Q G s t hst y x)
    (h_stationary_extension_green_marginal : ∀
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
    ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
      Measurable G ∧
      (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
        G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
      Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
        Measure.map G M.probability)
    (h_generic_speed_events_tail_measurable_provider : ∀ (lam : ℝ),
      @MeasurableSet _ genericPathTail (genericLowerSpeedEvent lam) ∧
      @MeasurableSet _ genericPathTail (genericUpperSpeedEvent lam))
    (h_stationary_extension_properties_provider : ∀
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
    (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      (∀ r x s y t z : ℝ,
        genericCocycle γ r x s y + genericCocycle γ s y t z =
          genericCocycle γ r x t z) ∧
      (∀ (s x r t y : ℝ) (hrt : r < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
        Real.exp (genericCocycle γ s x t y) =
          ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
      ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
    ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann Pnoise.1 W Z B)
    (F : CountableGreenReadout → SignedCocycle)
    (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
    (hread : ∀ ω, B ω = F (countableGreenReadout (Z ω)))
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (lam : ℝ) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
      ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t x : ℝ,
          let a := Real.exp (genericBusemannReadout F γ lam .minus ((t,0),(t,x)))
          let b := Real.exp (genericCocycle γ t 0 t x)
          let lower := fun y : ℝ =>
            (genericWholeLaw t (Q t y)).toMeasure.real (genericLowerSpeedEvent lam)
          let upper := fun y : ℝ =>
            (genericWholeLaw t (Q t y)).toMeasure.real (genericUpperSpeedEvent lam)
          (x < 0 → a * lower 0 ≤ b ∧ b * upper x ≤ a * upper 0) ∧
          (0 < x → a * upper 0 ≤ b ∧ b * lower x ≤ a * lower 0) := by

  classical
  let : IsProbabilityMeasure Pnoise.1 := Pnoise.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure Pnoise.1) :=
    ⟨measure_univ (μ := Pnoise.1)⟩
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨Ec, hEcm, hEc1, hcut⟩ := h_generic_speed_cutoff_inequality_provider M P hP ν hν
  obtain ⟨Er, hErm, hEr1, hratio⟩ := h_generic_ratio_martingale_convergence_provider M P hP ν hν
  obtain ⟨Eh, hEhm, hEh1, hharm⟩ := h_generic_polymer_tail_harmonic_provider M P hP ν hν
  obtain ⟨⟨Ea, hEam, hEa1, hadd⟩, _⟩ := h_stationary_extension_properties_provider M P hP ν hν
  obtain ⟨G, _, hG, hGlaw⟩ := h_stationary_extension_green_marginal M P ν hν
  obtain ⟨ε, _, hε, hεlim⟩ := Real.exists_seq_rat_strictAnti_tendsto 0
  let slope (j : Bool) (n : ℕ) : ℝ := if j then lam + (ε n : ℝ) else lam - (ε n : ℝ)
  have hslope (j : Bool) : Tendsto (slope j) atTop (𝓝 lam) := by
    cases j
    · simpa [slope] using tendsto_const_nhds.sub hεlim
    · simpa [slope] using tendsto_const_nhds.add hεlim
  -- Use one canonical environment for crossing, the ratio limits and Buscont.
  let sideLimits (ω : HermiteSobolev.HDual) := ∀ (t x : ℝ),
    Tendsto (fun mu : ℝ => B ω mu .minus ((t,0),(t,x))) (𝓝[<] lam)
      (𝓝 (B ω lam .minus ((t,0),(t,x)))) ∧
    Tendsto (fun mu : ℝ => B ω mu .minus ((t,0),(t,x))) (𝓝[>] lam)
      (𝓝 (B ω lam .plus ((t,0),(t,x))))
  have hsideae : ∀ᵐ ω ∂Pnoise.1, sideLimits ω := by
    rw [← Measure.ae_completion Pnoise.1]
    exact (original_noise_busemann_signed_side_limit Pnoise.1 W Z B hB).mono
      fun ω hω t x => hω t 0 t x lam .minus
  obtain ⟨C, hCm, hC1, hcross⟩ := green_crossing_provider Pnoise.1 W hW Z hZ
  obtain ⟨E₀, hE₀m, hE₀1, hpoint₀⟩ :=
    point_busemann_limit_fixed_slope_provider ι Pnoise W hW hrecall Z hZ B hB lam
  choose E hEm hE1 hpoint using fun (j : Bool) (n : ℕ) =>
    point_busemann_limit_fixed_slope_provider ι Pnoise W hW hrecall Z hZ B hB (slope j n)
  have hpoint₀ae : ∀ᵐ ω ∂Pnoise.1, ω ∈ E₀ := by
    exact ae_iff.mpr ((Measure.completion_apply Pnoise.1 E₀ᶜ).symm.trans
      ((prob_compl_eq_zero_iff (μ := HermiteSobolev.completedMeasure Pnoise.1) hE₀m).mpr hE₀1))
  have hpointae : ∀ᵐ ω ∂Pnoise.1, ∀ j n, ω ∈ E j n := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro n
    exact ae_iff.mpr ((Measure.completion_apply Pnoise.1 (E j n)ᶜ).symm.trans
      ((prob_compl_eq_zero_iff (μ := HermiteSobolev.completedMeasure Pnoise.1)
        (hEm j n)).mpr (hE1 j n)))
  have hCae : ∀ᵐ ω ∂Pnoise.1, ω ∈ C := (mem_ae_iff_prob_eq_one hCm).mpr hC1
  have hcanon := hCae.and (hpoint₀ae.and (hsideae.and hpointae))
  -- Transfer the physical continuous Green law, including the heat factor.
  have hgl : ν.map (fun γ : AppendixCExtension.Gamma => γ.1) =
      Pnoise.1.map (physicalGreen ∘ Z) :=
    physicalGreen_map_eq_of_extension_marginal M hG hGlaw hW hZ
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    strictTime_open.locallyCompactSpace
  let readout (g : PhysicalGreen) : CountableGreenReadout := fun q =>
    g ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)), by
      change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ)
      exact Rat.cast_lt.mpr q.2⟩
  have hreadout : Measurable readout := .of_eval fun _ => ContinuousMap.measurable_eval _
  have hcoord : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le .minus le_rfl))
  let encode (g : PhysicalGreen) := (g, F (readout g) lam .minus)
  have hencode : Measurable encode := measurable_id.prodMk (hcoord.comp (hF.comp hreadout))
  have htransfer := ae_readout_fiber Pnoise.1 (encode ∘ (physicalGreen ∘ Z))
    (hencode.comp ((show Measurable physicalGreen from measurable_physicalGreen).comp hZ.1)) hcanon
  rw [← Measure.map_map hencode ((show Measurable physicalGreen from measurable_physicalGreen).comp hZ.1),
    ← hgl, Measure.map_map hencode measurable_fst] at htransfer
  have hγae := ae_of_ae_map (hencode.comp measurable_fst).aemeasurable htransfer
  have hgood : ∀ᵐ γ ∂ν, (∃ ω, encode γ.1 = encode (physicalGreen (Z ω)) ∧
      ω ∈ C ∧ ω ∈ E₀ ∧ sideLimits ω ∧ (∀ j n, ω ∈ E j n)) ∧ γ ∈ Ec ∧ γ ∈ Er ∧ γ ∈ Eh ∧ γ ∈ Ea := by
    filter_upwards [hγae, (mem_ae_iff_prob_eq_one hEcm).mpr hEc1,
      (mem_ae_iff_prob_eq_one hErm).mpr hEr1, (mem_ae_iff_prob_eq_one hEhm).mpr hEh1,
      (mem_ae_iff_prob_eq_one hEam).mpr hEa1] with γ hg hc hr hh ha
    exact ⟨hg, hc, hr, hh, ha⟩
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro γ hγ Q hQ t x
  obtain ⟨⟨ω, hpair, hωc, hω₀, hside, hω⟩, hc, hr, hh, ha⟩ :=
    Classical.byContradiction (fun hn => hγ (hNsub hn))
  have hg : γ.1 = physicalGreen (Z ω) := congrArg Prod.fst hpair
  obtain ⟨hpos, hratioγ⟩ := hratio γ hr
  obtain ⟨_, haddγ, _⟩ := hadd γ ha
  obtain ⟨hlo, hup⟩ := h_generic_speed_events_tail_measurable_provider lam
  obtain ⟨hdom₀, _⟩ := hpoint₀ ω hω₀
  choose hdom hp using fun j n => hpoint j n ω (hω j n)
  have hreadγ : genericBusemannReadout F γ lam .minus = B ω lam .minus := by
    rw [hread ω]
    exact congrArg Prod.snd hpair
  simp only [hreadγ]
  let a := Real.exp (B ω lam .minus ((t,0),(t,x)))
  let b := Real.exp (genericCocycle γ t 0 t x)
  let μ := (Q t 0).toMeasure
  let U := genericUpperSpeedEvent lam
  let L := genericLowerSpeedEvent lam
  let A (j : Bool) (n : ℕ) := Real.exp (B ω (slope j n) .minus ((t,0),(t,x)))
  let rVal (n : ℕ) := min t 0 - (n : ℝ) - 1
  have hrt (n : ℕ) : rVal n < t := by dsimp [rVal]; linarith [min_le_left t (0 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hr0 (n : ℕ) : rVal n < 0 := by dsimp [rVal]; linarith [min_le_right t (0 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  let r (n : ℕ) : GenericRatioTime γ t t 0 := ⟨rVal n, hrt n, hrt n, fun h z => hpos _ _ h z _⟩
  let r₀ (n : ℕ) : BackwardPolymerTime 0 := ⟨rVal n, (hr0 n).le, hr0 n⟩
  have hrval : Tendsto rVal atTop atBot := by
    simpa only [rVal, Function.comp_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (tendsto_atBot_add_const_right _ (min t 0 - 1) (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hrfilter : Tendsto r atTop (genericRatioTimeFilter γ t t 0) :=
    tendsto_comap_iff.mpr hrval
  let ray (j : Bool) (k n : ℕ) :=
    genericPointRatio γ t x t 0 (r n) (-slope j k * rVal n)
  have hray (j : Bool) (k : ℕ) : Tendsto (ray j k) atTop (𝓝 (A j k)) :=
    ray_limit hg (hp j k) r hrval
  -- Buscont gives the outer limits, and the two signs agree at the fixed slope.
  have hAlim (j : Bool) : Tendsto (A j) atTop (𝓝 a) := by
    apply (Real.continuous_exp.continuousAt (x := B ω lam .minus ((t,0),(t,x)))).tendsto.comp
    cases j
    · apply (hside t x).1.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨hslope false, Eventually.of_forall fun k => by
        simpa only [slope, Bool.false_eq_true, ite_false, Set.mem_Iio, sub_lt_self_iff] using hε k⟩
    · have hsign : B ω lam .minus = B ω lam .plus := hdom₀
      rw [hsign]
      apply (hside t x).2.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨hslope true, Eventually.of_forall fun k => by
        simpa only [slope, ite_true, Set.mem_Ioi, lt_add_iff_pos_right] using hε k⟩
  -- Crossing increases the ratio for positive terminal displacement and decreases it for negative displacement.
  have hinc (hx : 0 < x) (n : ℕ) : Monotone (genericPointRatio γ t x t 0 (r n)) := by
    apply StrictMono.monotone
    intro v w hvw
    obtain ⟨_, _, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, h⟩ :=
      hcross ω hωc 0 x hx _ _ (hrt n) v w hvw
    change genericPointRatio γ t x t 0 (r n) v < genericPointRatio γ t x t 0 (r n) w
    simp only [genericPointRatio, genericGreen, hg]
    exact h
  have hdec (hx : x < 0) (n : ℕ) : Antitone (genericPointRatio γ t x t 0 (r n)) := by
    apply StrictAnti.antitone
    intro v w hvw
    obtain ⟨_, _, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, h⟩ :=
      hcross ω hωc x 0 hx _ _ (hrt n) v w hvw
    have hv₀ := hpos (rVal n) t (hrt n) v 0
    have hw₀ := hpos (rVal n) t (hrt n) w 0
    have hvₓ := hpos (rVal n) t (hrt n) v x
    have hwₓ := hpos (rVal n) t (hrt n) w x
    apply (div_lt_div_iff₀ hw₀ hv₀).mpr
    have hh' := (div_lt_div_iff₀ hvₓ hwₓ).mp
      (show genericGreen γ (rVal n) v t 0 (hrt n) / genericGreen γ (rVal n) v t x (hrt n) <
        genericGreen γ (rVal n) w t 0 (hrt n) / genericGreen γ (rVal n) w t x (hrt n) by
        simp only [genericGreen, hg]
        exact h)
    change genericGreen γ (rVal n) w t x (hrt n) * genericGreen γ (rVal n) v t 0 (hrt n) <
      genericGreen γ (rVal n) v t x (hrt n) * genericGreen γ (rVal n) w t 0 (hrt n)
    exact ((mul_comm _ _).trans_lt hh').trans_eq (mul_comm _ _)
  let f (n : ℕ) := genericRatioMartingale γ t x t 0 (r n)
  obtain ⟨hf, _, J, hJ, hJae, _, hJL1⟩ := hratioγ Q hQ t x t 0
  have hfn (n : ℕ) : Integrable (f n) μ := hf (r n)
  have hfpos (n : ℕ) (X : BackwardPolymerPath t) : 0 ≤ f n X :=
    div_nonneg (hpos _ _ _ _ _).le (hpos _ _ _ _ _).le
  have hfeval (n : ℕ) (X : BackwardPolymerPath t) :
      f n X = genericPointRatio γ t x t 0 (r n) (genericWholePath t X (rVal n)) :=
    congrArg (fun z => genericPointRatio γ t x t 0 (r n) (X z))
      (Subtype.ext (min_eq_left (hrt n).le).symm)
  have hprob (y : ℝ) {D : Set C(ℝ, ℝ)} (hD : MeasurableSet D) :
      (genericWholeLaw t (Q t y)).toMeasure.real D =
        (Q t y).toMeasure.real (genericWholePath t ⁻¹' D) := by
    exact congrArg ENNReal.toReal (Measure.map_apply (wholePath_measurable t) hD)
  have hεpos (k : ℕ) : 0 < ε k := by exact_mod_cast hε k
  have hweighted {D : Set C(ℝ, ℝ)} (hD : @MeasurableSet _ genericPathTail D) (n : ℕ) :
      (∫ X in genericWholePath t ⁻¹' D, f n X ∂μ) =
        b * (genericWholeLaw t (Q t x)).toMeasure.real D := by
    -- Condition the weighted integral at r under the zero-root law and cancel the Green quotient.
    have hrestart := generic_tail_ratio_setIntegral hQ hpos haddγ (r n) (hfn n) hD
    -- Harmonicity identifies the resulting restart integral at the displaced root.
    exact hrestart.2.2.trans (congrArg (b * ·)
      (hharm γ hh Q hQ D hD (rVal n) t x (hrt n)).2.symm)
  -- The L¹ limit can be tested against the same event under the root at zero.
  have htail {D : Set C(ℝ, ℝ)} (hD : @MeasurableSet _ genericPathTail D) :
      (∫ X in genericWholePath t ⁻¹' D, J X ∂μ) =
        b * (genericWholeLaw t (Q t x)).toMeasure.real D := by
    have hlim := tendsto_tail_integral_of_L1 hfn hJ (hJL1.comp hrfilter)
      (G := genericWholePath t ⁻¹' D)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hweighted hD n).symm)
  -- Integrate the pointwise upper comparison on the indicated tail event.
  have hupper (j : Bool) (D : Set C(ℝ, ℝ)) (hD : @MeasurableSet _ genericPathTail D)
      (hcomp : ∀ k X, genericWholePath t X ∈ D → ∀ᶠ n in atTop, f n X ≤ ray j k n) :
      b * (genericWholeLaw t (Q t x)).toMeasure.real D ≤
        a * (genericWholeLaw t (Q t 0)).toMeasure.real D := by
    have hd : MeasurableSet D := tail_ambient_measurable hD
    have hpre := (wholePath_measurable t) hd
    have hJle : J ≤ᵐ[μ.restrict (genericWholePath t ⁻¹' D)] fun _ => a := by
      filter_upwards [ae_restrict_of_ae hJae, ae_restrict_mem hpre] with X hX hXD
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (hAlim j)
      exact Eventually.of_forall fun k =>
        le_of_tendsto_of_tendsto (hX.comp hrfilter) (hray j k) (hcomp k X hXD)
    calc
      _ = ∫ X in genericWholePath t ⁻¹' D, J X ∂μ := (htail hD).symm
      _ ≤ ∫ _ in genericWholePath t ⁻¹' D, a ∂μ :=
        setIntegral_mono_ae_restrict hJ.integrableOn (integrable_const a).integrableOn hJle
      _ = _ := by rw [setIntegral_const, hprob 0 hd, smul_eq_mul, mul_comm]
  constructor
  · intro hx
    constructor
    · -- First send the repaired lower cutoff to the past, then shrink the rational bracket.
      apply le_of_tendsto_of_tendsto ((hAlim true).mul tendsto_const_nhds) tendsto_const_nhds
      apply Eventually.of_forall
      intro k
      have hlim := (h_generic_speed_cutoff_probability_limit_provider (genericWholeLaw t (Q t 0))
        lam (ε k) (hεpos k)).comp hrval
      apply le_of_tendsto_of_tendsto ((hray true k).mul hlim) tendsto_const_nhds
      apply Eventually.of_forall
      intro n
      obtain ⟨_, hle, he⟩ := (hcut γ hc).2 Q hQ t x lam hx (ε k) (hεpos k) (r n)
      exact he ▸ hle
    · -- On the upper event the Green ratio at the lower position is an upper bound.
      apply hupper false U hup
      intro k X hX
      filter_upwards [(speed_cutoffs_eventually r₀ hrval (hε k)).2
        (genericWholePath t X) hX] with n hn
      rw [hfeval]
      exact hdec hx n hn
  · intro hx
    constructor
    · -- Reflect the cutoff comparison and use bounded convergence for the reflected cutoff.
      apply le_of_tendsto_of_tendsto ((hAlim false).mul tendsto_const_nhds) tendsto_const_nhds
      apply Eventually.of_forall
      intro k
      have hUm := tail_ambient_measurable hup
      have hlim := upper_cutoff_limit (genericWholeLaw t (Q t 0)) hUm (hε k) r₀ hrval
      apply le_of_tendsto_of_tendsto ((hray false k).mul hlim) tendsto_const_nhds
      apply Eventually.of_forall
      intro n
      let D := U ∩ {X | -(lam - (ε k : ℝ)) * rVal n ≤ X (rVal n)}
      have hD : MeasurableSet D :=
        hUm.inter (measurableSet_le measurable_const (ContinuousMap.measurable_eval _))
      have hpre := (wholePath_measurable t) hD
      have hcmp : ∀ᵐ X ∂μ.restrict (genericWholePath t ⁻¹' D), ray false k n ≤ f n X := by
        filter_upwards [ae_restrict_mem hpre] with X hX
        rw [hfeval]
        exact hinc hx n hX.2
      have hfull : (∫ X, f n X ∂μ) = b := by
        have hu : @MeasurableSet _ genericPathTail (Set.univ : Set C(ℝ, ℝ)) := .univ
        have h := hweighted hu n
        simpa only [Set.preimage_univ, Measure.restrict_univ, probReal_univ,
          mul_one] using h
      calc
        _ = ∫ _ in genericWholePath t ⁻¹' D, ray false k n ∂μ := by
          rw [setIntegral_const, ← hprob 0 hD, smul_eq_mul, mul_comm]
        _ ≤ ∫ X in genericWholePath t ⁻¹' D, f n X ∂μ :=
          setIntegral_mono_ae_restrict (integrable_const _).integrableOn (hfn n).integrableOn hcmp
        _ ≤ ∫ X, f n X ∂μ := setIntegral_le_integral (hfn n)
          (Eventually.of_forall (hfpos n))
        _ = b := hfull
    · -- With the opposite spatial order the lower speed event gives the upper ratio bound.
      apply hupper true L hlo
      intro k X hX
      filter_upwards [(speed_cutoffs_eventually r₀ hrval (hε k)).1
        (genericWholePath t X) hX] with n hn
      rw [hfeval]
      exact hinc hx n hn

end KPZErgodicity
end
