module

public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.GenericSeparatedIncrementInf
public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.GenericSpatialScalingFilter
public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.HasUnboundedRightSpeedSupport
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedMixture
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedLawProperties
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedMixtureBounds
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
import KPZErgodicity.Main.GreenReconstruction.SignedSpatialMonotonicity
import KPZErgodicity.Main.Provider.BrownianEnvelope.BusemannOneSidedEnvelopeExists
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import HermiteSobolev.Space.Inclusion
import HermiteSobolev.Space.DualBorel
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Setting.Provider.RnFieldRegular
import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

universe u

-- Compact images give measurable subsets of the good readouts, even when
-- the property quantifies over every real slope.
private theorem ae_map_of_ae_readout
    {X Y : Type*} [t : TopologicalSpace X] [pX : PolishSpace X] [mX : MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (m : Measure X) [IsFiniteMeasure m] {f : X → Y} (hf : Measurable f)
    {good : Y → Prop} (hgood : ∀ᵐ x ∂m, good (f x)) :
    ∀ᵐ y ∂m.map f, good y := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  obtain ⟨top, htop, hfc, hPolish⟩ := hf.exists_continuous
  have hBorel : mX = @borel X top := calc
    mX = @borel X t := BorelSpace.measurable_eq
    _ = @borel X top := (borel_eq_borel_of_le hPolish pX htop).symm
  let : TopologicalSpace X := top
  let : PolishSpace X := hPolish
  let : BorelSpace X := ⟨hBorel⟩
  -- Approximate the good source set by compacts in the refined Polish topology.
  apply ae_iff.mpr
  by_contra hbad
  obtain ⟨K, hKN, hKc, hKsmall⟩ :=
    hNm.compl.exists_isCompact_sdiff_lt (measure_ne_top m _) hbad
  have hKm : MeasurableSet (f '' K) := (hKc.image hfc).isClosed.measurableSet
  apply lt_irrefl (m.map f {y | ¬good y})
  calc
    m.map f {y | ¬good y} ≤ m.map f (f '' K)ᶜ := by
      apply measure_mono
      rintro y hy ⟨x, hx, rfl⟩
      exact hKN hx (hN hy)
    _ = m (f ⁻¹' (f '' K)ᶜ) := Measure.map_apply hf hKm.compl
    _ ≤ m (Nᶜ \ K ∪ N) := by
      apply measure_mono
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inr hxN
      · exact Or.inl ⟨hxN, fun hxK => hx ⟨x, hxK, rfl⟩⟩
    _ ≤ m (Nᶜ \ K) + m N := measure_union_le _ _
    _ < m.map f {y | ¬good y} := by simpa only [hN0, add_zero] using hKsmall

-- Compare the two regions in the covariance with the indicator of the slope tail.
private theorem tail_mul_lintegral_le_setLIntegral
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {f : ℝ → ℝ≥0∞}
    (hf : Monotone f) (L : ℝ) :
    ρ (Set.Ioi L) * (∫⁻ lam, f lam ∂ρ) ≤ ∫⁻ lam in Set.Ioi L, f lam ∂ρ := by
  let S := Set.Ioi L
  have hS : MeasurableSet S := measurableSet_Ioi
  -- The boundary weight bounds the lower region from above and the tail from below.
  have hlo : (∫⁻ lam in Sᶜ, f lam ∂ρ) ≤ f L * ρ Sᶜ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hS.compl fun lam hlam =>
      hf (le_of_not_gt hlam))
  have hhi : f L * ρ S ≤ ∫⁻ lam in S, f lam ∂ρ := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hS fun lam hlam =>
      hf (le_of_lt hlam))
  -- The cross terms compare the two independent draws on opposite sides of L.
  have hcross : ρ S * (∫⁻ lam in Sᶜ, f lam ∂ρ) ≤
      ρ Sᶜ * (∫⁻ lam in S, f lam ∂ρ) :=
    calc
      _ ≤ ρ S * (f L * ρ Sᶜ) := mul_le_mul_right hlo _
      _ = ρ Sᶜ * (f L * ρ S) := by ac_rfl
      _ ≤ _ := mul_le_mul_right hhi _
  calc
    ρ S * (∫⁻ lam, f lam ∂ρ) =
        ρ S * (∫⁻ lam in S, f lam ∂ρ) + ρ S * (∫⁻ lam in Sᶜ, f lam ∂ρ) := by
      rw [← lintegral_add_compl f hS, mul_add]
    _ ≤ (ρ S + ρ Sᶜ) * (∫⁻ lam in S, f lam ∂ρ) := by
      rw [add_mul]
      exact add_le_add_right hcross _
    _ = ∫⁻ lam in S, f lam ∂ρ := by rw [prob_add_prob_compl hS, one_mul]

private theorem log_add_one_le_quarter {lam : ℝ}
    (hlam : 8 * (|Real.log 8| + 1) ≤ lam) : Real.log lam + 1 ≤ lam / 4 := by
  have hp : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hlog := Real.log_le_sub_one_of_pos (show 0 < lam / 8 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at hlog
  linarith only [hlog, hlam, le_abs_self (Real.log 8)]

-- The two envelope errors cost at most a quarter of the linear terms in bb735.
private theorem separated_busemann_bound (b : SignedCocycle)
    {lam0 : {l : ℝ // 0 < l}} (henv : busemann_one_sided_envelope b lam0)
    {L lam mu t x y : ℝ} (hL : lam0.1 ≤ L)
    (hlog : 8 * (|Real.log 8| + 1) ≤ L) (hlam : L ≤ lam)
    (ht : 0 < t) (hx : 0 ≤ x) (hxmu : x ≤ mu) (hy : 2 * mu ≤ y) (hmu : 0 < mu) :
    b lam .plus ((0,0),(0,t * x)) + (-2 + L * mu / 4 * t) ≤
      b lam .minus ((0,0),(0,t * y)) := by
  have hxp := mul_nonneg ht.le hx
  have hyp : 0 ≤ t * y := mul_nonneg ht.le (by linarith only [hy, hmu])
  have hlo := (abs_le.mp (henv lam (hL.trans hlam) .minus (t * y) hyp)).1
  have hhi := (abs_le.mp (henv lam (hL.trans hlam) .plus (t * x) hxp)).2
  have hquarter := log_add_one_le_quarter (hlog.trans hlam)
  have hgeom : L * mu / 4 ≤ 3 / 4 * lam * y - 5 / 4 * lam * x := by
    have hpos : 0 ≤ lam := (lam0.2.le.trans hL).trans hlam
    have hleft := mul_le_mul_of_nonneg_left hxmu hpos
    have hright := mul_le_mul_of_nonneg_left hy hpos
    have hcut := mul_le_mul_of_nonneg_right hlam hmu.le
    linarith only [hleft, hright, hcut]
  have hxerr := mul_le_mul_of_nonneg_right hquarter hxp
  have hyerr := mul_le_mul_of_nonneg_right hquarter hyp
  have hlinear := mul_le_mul_of_nonneg_right hgeom ht.le
  linear_combination hlo + hhi + hxerr + hyerr + hlinear

-- Start with the lower mixture at ty, compare on the tail, and finish with
-- the upper mixture at tx, always using the speed law at (0,0).
private theorem separated_mixture_bound (γ : AppendixCExtension.Gamma)
    (Q : GenericPolymerFamily) (b : SignedCocycle)
    [IsProbabilityMeasure (genericSpeedLaw 0 (Q 0 0))]
    (hmix : ∀ (t x y : ℝ), x < y →
      genericSpeedMixture t (Q t x) b .minus x y ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
      ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
        genericSpeedMixture t (Q t x) b .plus x y)
    {lam0 : {l : ℝ // 0 < l}} (henv : busemann_one_sided_envelope b lam0)
    (hmono : ∀ z : ℝ, 0 < z → Monotone (fun lam => b lam .plus ((0,0),(0,z))))
    {L mu t x y : ℝ} (hL : lam0.1 ≤ L) (hlog : 8 * (|Real.log 8| + 1) ≤ L)
    (htail : 0 < genericSpeedLaw 0 (Q 0 0) (Set.Ioi L))
    (hmu : 0 < mu) (ht : 0 < t) (hx : 0 < x) (hxmu : x ≤ mu) (hy : 2 * mu ≤ y) :
    -2 + L * mu / 4 * t + Real.log ((genericSpeedLaw 0 (Q 0 0) (Set.Ioi L)).toReal) ≤
      genericCocycle γ 0 0 0 (t * y) - genericCocycle γ 0 0 0 (t * x) := by
  let ρ := genericSpeedLaw 0 (Q 0 0)
  let S := Set.Ioi L
  let c := -2 + L * mu / 4 * t
  let w := busemannMixtureWeight b .plus 0 0 (t * x)
  let v := busemannMixtureWeight b .minus 0 0 (t * y)
  have hS : MeasurableSet S := measurableSet_Ioi
  have hx' := mul_pos ht hx
  have hy' : 0 < t * y := mul_pos ht (by linarith only [hy, hmu])
  have hmonow : Monotone w := fun _ _ hab => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (hmono (t * x) hx' hab))
  have hpoint : ∀ᵐ lam ∂ρ.restrict S, ENNReal.ofReal (Real.exp c) * w lam ≤ v lam := by
    apply ae_restrict_of_forall_mem hS
    intro lam hlam
    have hb := separated_busemann_bound b henv hL hlog (le_of_lt hlam) ht hx.le hxmu hy hmu
    unfold w v busemannMixtureWeight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [add_comm c] using hb))
  -- Keep the upper mixture in the extended integral through the comparison.
  have hbound :
      ENNReal.ofReal (Real.exp c) * ρ S *
          ENNReal.ofReal (Real.exp (genericCocycle γ 0 0 0 (t * x))) ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ 0 0 0 (t * y))) := calc
    _ ≤ ENNReal.ofReal (Real.exp c) * ρ S * (∫⁻ lam, w lam ∂ρ) :=
      mul_le_mul_right (hmix 0 0 (t * x) hx').2 _
    _ ≤ ENNReal.ofReal (Real.exp c) * (∫⁻ lam in S, w lam ∂ρ) := by
      rw [mul_assoc]
      exact mul_le_mul_right (tail_mul_lintegral_le_setLIntegral ρ hmonow L) _
    _ = ∫⁻ lam in S, ENNReal.ofReal (Real.exp c) * w lam ∂ρ :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ lam in S, v lam ∂ρ := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ lam, v lam ∂ρ := setLIntegral_le_lintegral _ _
    _ ≤ _ := (hmix 0 0 (t * y) hy').1
  -- The actual positive tail mass becomes an additive logarithm.
  have hpos : 0 < (ρ S).toReal := ENNReal.toReal_pos htail.ne' (measure_ne_top ρ S)
  have he :
      ENNReal.ofReal (Real.exp (c + Real.log (ρ S).toReal + genericCocycle γ 0 0 0 (t * x))) ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ 0 0 0 (t * y))) := by
    rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_log hpos,
      ENNReal.ofReal_toReal (measure_ne_top ρ S)]
    exact hbound
  have hlogbound := Real.exp_le_exp.mp
    ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp he)
  exact le_sub_iff_add_le.mpr hlogbound

private theorem separated_increment_tendsto (γ : AppendixCExtension.Gamma)
    (Q : GenericPolymerFamily) (b : SignedCocycle)
    [IsProbabilityMeasure (genericSpeedLaw 0 (Q 0 0))]
    (hmix : ∀ (t x y : ℝ), x < y →
      genericSpeedMixture t (Q t x) b .minus x y ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
      ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
        genericSpeedMixture t (Q t x) b .plus x y)
    {lam0 : {l : ℝ // 0 < l}} (henv : busemann_one_sided_envelope b lam0)
    (hmono : ∀ z : ℝ, 0 < z → Monotone (fun lam => b lam .plus ((0,0),(0,z))))
    (hsupp : has_unbounded_right_speed_support 0 (Q 0 0))
    (mu : ℝ) (hmu : 0 < mu) :
    Tendsto (genericSeparatedIncrementInf γ mu) genericSpatialScalingFilter (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro a
  -- Choose the cutoff so that the scaled linear rate exceeds the test level.
  let L := max (max lam0.1 (8 * (|Real.log 8| + 1))) (4 * (a + 2) / mu)
  have hL : lam0.1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hlog : 8 * (|Real.log 8| + 1) ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hrate : a + 2 ≤ L * mu / 4 := by
    have h := (div_le_iff₀ hmu).mp (le_max_right (max lam0.1 (8 * (|Real.log 8| + 1)))
      (4 * (a + 2) / mu))
    linarith only [h]
  let k := Real.log ((genericSpeedLaw 0 (Q 0 0) (Set.Ioi L)).toReal)
  have hT : Tendsto (fun T : GenericSpatialScalingTime => T.1)
      genericSpatialScalingFilter atTop := tendsto_comap
  filter_upwards [hT.eventually_ge_atTop (2 - k)] with T hlarge
  have hall (x y : ℝ) (hx : 0 ≤ x) (hxmu : x ≤ mu) (hy : 2 * mu ≤ y) :
      -2 + L * mu / 4 * T.1 + k ≤
        genericCocycle γ 0 0 0 (T.1 * y) - genericCocycle γ 0 0 0 (T.1 * x) := by
    -- Extend the uniform bound to x = 0 by continuity of the generic cocycle.
    have hclosed : IsClosed {x : ℝ | -2 + L * mu / 4 * T.1 + k ≤
        genericCocycle γ 0 0 0 (T.1 * y) - genericCocycle γ 0 0 0 (T.1 * x)} := by
      apply isClosed_le continuous_const
      unfold genericCocycle
      fun_prop
    have hsub : Set.Ioc 0 mu ⊆ {x : ℝ | -2 + L * mu / 4 * T.1 + k ≤
        genericCocycle γ 0 0 0 (T.1 * y) - genericCocycle γ 0 0 0 (T.1 * x)} :=
      fun _ hz => separated_mixture_bound γ Q b hmix henv hmono hL hlog (hsupp L)
        hmu T.2 hz.1 hz.2 hy
    exact closure_minimal hsub hclosed (by rw [closure_Ioc hmu.ne]; exact ⟨hx, hxmu⟩)
  -- A uniform lower bound by a + 1 survives the infimum over the whole region.
  refine (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right a zero_lt_one)).trans_le ?_
  unfold genericSeparatedIncrementInf
  refine le_iInf fun p => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨hx, hxmu, hy⟩ := p.2
  unfold genericScaledSpatialIncrement
  apply (le_div_iff₀ T.2).mpr
  have h := hall p.1.1 p.1.2 hx hxmu hy
  have hrateT := mul_le_mul_of_nonneg_right hrate T.2.le
  linarith only [h, hlarge, hrateT, T.2]

private theorem measurable_countable_green_readout : Measurable countableGreenReadout := by
  apply Measurable.of_eval
  intro q
  have ht : (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) := Rat.cast_lt.mpr q.2
  change Measurable (fun z : GreensCDRP.NormalizedGreenFunction =>
    GreensCDRP.heat ((q.1.2.1 : ℝ) - q.1.1.1) ((q.1.2.2 : ℝ) - q.1.1.2) *
      z (⟨((q.1.1.1 : ℝ), q.1.1.2, q.1.2.1, q.1.2.2), ht.le⟩, 1))
  exact measurable_const.mul (ContinuousMap.measurable_eval _)

private theorem countable_green_readout_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    {G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)} (hG : Measurable G)
    (hpoint : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability)
    (Pn : Measure HermiteSobolev.HDual) [IsProbabilityMeasure Pn]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) (hW : GreensCDRP.IsWhiteNoise Pn W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField Pn W Z) :
    IdentDistrib (fun ω => countableGreenReadout (Z ω)) genericCountableGreenReadout Pn ν := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- The same rational evaluations of the physical kernels preserve the marginal equality.
  let eval : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → CountableGreenReadout :=
    fun z q => z ⟨((q.1.1.1 : ℝ), (q.1.1.2 : ℝ), (q.1.2.1 : ℝ), (q.1.2.2 : ℝ)),
      by
        change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ)
        exact Rat.cast_lt.mpr q.2⟩
  have heval : Measurable eval := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hM : eval ∘ G = fun ω => countableGreenReadout (M.green ω) := by
    funext ω q
    exact hpoint ω _
  have hmarginal : IdentDistrib genericCountableGreenReadout
      (fun ω => countableGreenReadout (M.green ω)) ν M.probability := by
    have h : IdentDistrib (fun γ : AppendixCExtension.Gamma => γ.1) G ν M.probability :=
      ⟨measurable_fst.aemeasurable, hG.aemeasurable, hlaw⟩
    rw [← hM]
    exact h.comp heval
  -- Universality of the normalized law identifies the auxiliary noise readout.
  exact ((normalizedGreenField_identDistrib_of_whiteNoise Pn M.probability W M.noise
    hW M.whiteNoise Z M.green hZ M.rnField).comp measurable_countable_green_readout).trans
      hmarginal.symm

-- The dependency types retain the binder names of their approved interfaces.
set_option linter.unusedVariables false in
/-- In `lm:bb559`, unbounded right speed support forces the scaled increment
between the separated positive spatial regions to diverge. This core uses
`stationary_extension_green_marginal` (KM-PROVE-MAIN-GREEN-MARGINAL),
`generic_speed_law_properties_provider` (KM-PROVE-MAIN-SPEED-LAW), and
`generic_speed_mixture_bounds_provider` (KM-PROVE-MAIN-MIXTURE). -/
theorem generic_spatial_increment_diverges_of_unbounded_speed_support_provider_of_deps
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
    (h_generic_speed_law_properties_provider : ∀
      {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
          AEMeasurable (fun X => -genericSpeedLimsup X)
            (genericWholeLaw t (Q t x)).toMeasure ∧
          (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
            ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
              -genericSpeedLimsup X = (-v : ℝ)) ∧
          genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
          IsProbabilityMeasure (genericSpeedLaw t (Q t x)))
    (h_generic_speed_mixture_bounds_provider : ∀
      (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann Pnoise.1 W Z B)
      {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ F : CountableGreenReadout → SignedCocycle,
        @Measurable _ _ inferInstance signedCocycleSigma F ∧
        (∀ ω, B ω = F (countableGreenReadout (Z ω))) ∧
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            (∀ (t x y : ℝ), x < y → ∀ sig : BusemannSign,
              Measurable (busemannMixtureWeight (genericBusemannReadout F γ) sig t x y)) ∧
            (∀ (t x y : ℝ), x < y →
              genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y ≤
                ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
              ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
                genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .plus x y) ∧
            ∀ (t x y : ℝ), x < y →
              Integrable (fun lam => Real.exp
                (genericBusemannReadout F γ lam .minus ((t,x),(t,y))))
                (genericSpeedLaw t (Q t x)) ∧
              genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y < ⊤)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        has_unbounded_right_speed_support 0 (Q 0 0) →
          ∀ mu : ℝ, 0 < mu →
            Tendsto (genericSeparatedIncrementInf γ mu) genericSpatialScalingFilter (𝓝 ⊤) := by
  classical
  let : IsProbabilityMeasure ν := hν.1
  -- Realize one original-noise Busemann field for the envelope and mixture bounds.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨m, hm, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let Pnoise : HermiteSobolev.CanonicalMeasure ι := ⟨m, hm⟩
  let : IsProbabilityMeasure Pnoise.1 := hm.1
  obtain ⟨W, hW0, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι Pnoise
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider Pnoise.1 W).1 hW0
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ Pnoise.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Pnoise W hW hrecall Z hZ
  obtain ⟨F, _, hread, Em, hEm, hEm1, hmixture⟩ :=
    h_generic_speed_mixture_bounds_provider ι Pnoise W hW hrecall Z hZ B hB M P hP ν hν
  obtain ⟨lam0, _, henv⟩ :=
    busemann_one_sided_envelope_exists_provider ι Pnoise W hW hrecall Z hZ B hB
  have horder := original_noise_busemann_spatial_slope_monotonicity Pnoise.1 W hW Z hZ B hB
  -- Transport the envelope and slope order by the Green marginal using that same F.
  obtain ⟨G, hG, hpoint, hlaw⟩ := h_stationary_extension_green_marginal M P ν hν
  have hdist := countable_green_readout_identDistrib M ν hG hpoint hlaw Pnoise.1 W hW Z hZ
  let Good (z : CountableGreenReadout) :=
    (∃ l, busemann_one_sided_envelope (F z) l) ∧
      ∀ x : ℝ, 0 < x → Monotone (fun lam => F z lam .plus ((0,0),(0,x)))
  have hsource : ∀ᵐ ω ∂Pnoise.1, Good (countableGreenReadout (Z ω)) := by
    change ∀ᵐ ω ∂HermiteSobolev.completedMeasure Pnoise.1, Good (countableGreenReadout (Z ω))
    filter_upwards [henv, horder] with ω he ho
    dsimp only [Good]
    rw [← hread ω]
    refine ⟨⟨lam0 ω, he⟩, fun x hx a b hab => ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    · exact (ho 0 0 x a b hx hab).2.1.trans (ho 0 0 x a b hx hab).2.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  have hmap : ∀ᵐ z ∂Measure.map (fun ω => countableGreenReadout (Z ω)) Pnoise.1, Good z :=
    ae_map_of_ae_readout Pnoise.1 (measurable_countable_green_readout.comp hZ.1) hsource
  rw [hdist.map_eq] at hmap
  have hgood : ∀ᵐ γ ∂ν, Good (genericCountableGreenReadout γ) :=
    ae_of_ae_map hdist.aemeasurable_snd hmap
  -- Intersect with the mixture and probability events before quantifying over Q.
  obtain ⟨Es, hEs, hEs1, hspeed⟩ := h_generic_speed_law_properties_provider M P hP ν hν
  have hEmAE : ∀ᵐ γ ∂ν, γ ∈ Em := (mem_ae_iff_prob_eq_one hEm).mpr hEm1
  have hEsAE : ∀ᵐ γ ∂ν, γ ∈ Es := (mem_ae_iff_prob_eq_one hEs).mpr hEs1
  have hfull : ∀ᵐ γ ∂ν, γ ∈ Em ∧ γ ∈ Es ∧ Good (genericCountableGreenReadout γ) :=
    hEmAE.and (hEsAE.and hgood)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfull)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_zero_iff hNm.compl).mp ?_, ?_⟩
  · simpa only [compl_compl] using hN0
  intro γ hγ Q hQ hsupp mu hmu
  have hγgood : γ ∈ Em ∧ γ ∈ Es ∧ Good (genericCountableGreenReadout γ) :=
    not_not.mp (fun h => hγ (hN h))
  obtain ⟨hγm, hγs, ⟨l, henvγ⟩, hmono⟩ := hγgood
  let : IsProbabilityMeasure (genericSpeedLaw 0 (Q 0 0)) := (hspeed γ hγs Q hQ 0 0).2.2.2
  exact separated_increment_tendsto γ Q (genericBusemannReadout F γ)
    (hmixture γ hγm Q hQ).2.1 henvγ hmono hsupp mu hmu

end KPZErgodicity

end

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

/-- In `lm:bb559`, unbounded right speed support forces divergence of the
scaled generic spatial increment. -/
theorem generic_spatial_increment_diverges_of_unbounded_speed_support_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        has_unbounded_right_speed_support 0 (Q 0 0) →
          ∀ mu : ℝ, 0 < mu →
            Tendsto (genericSeparatedIncrementInf γ mu) genericSpatialScalingFilter (𝓝 ⊤) := by
  exact generic_spatial_increment_diverges_of_unbounded_speed_support_provider_of_deps
    stationary_extension_green_marginal generic_speed_law_properties_provider
    generic_speed_mixture_bounds_provider M P hP ν hν

end KPZErgodicity

end
