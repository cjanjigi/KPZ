module

public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedMixture
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
public import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing
public import KPZErgodicity.Main.Provider.SpeedMixture.GenericSpeedLawProperties
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericRatioMartingaleConvergence
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericRatioExpectation
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import HermiteSobolev.Space.DualBorel
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
-- One cofinal sequence serves the speed, Green ratios, and L¹ limit in `lm:bb555`.

/-- A sequence of times strictly earlier than both zero and the target time (`lm:bb555`). -/
private def earlierTime (t : ℝ) (n : ℕ) : ℝ := min t 0 - ((n : ℝ) + 1)

/-- The earlier times lie below both zero and the target (`lm:bb555`). -/
private theorem earlierTime_lt (t : ℝ) (n : ℕ) : earlierTime t n < t ∧ earlierTime t n < 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  exact ⟨(sub_lt_self _ hn).trans_le (min_le_left _ _),
    (sub_lt_self _ hn).trans_le (min_le_right _ _)⟩

/-- The cofinal earlier times tend to negative infinity (`lm:bb555`). -/
private theorem tendsto_earlierTime (t : ℝ) : Tendsto (earlierTime t) atTop atBot := by
  apply tendsto_atBot.2
  intro c
  filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) (min t 0 - c)] with n hn
  dsimp [earlierTime]
  linarith

/-- Positive Green values make the cofinal times valid ratio times (`lm:bb555`). -/
private def earlierRatioTime (γ : AppendixCExtension.Gamma) (t x : ℝ)
    (hp : ∀ (r : ℝ) (hrt : r < t) (z : ℝ), 0 < genericGreen γ r z t x hrt)
    (n : ℕ) : GenericRatioTime γ t t x :=
  ⟨earlierTime t n, (earlierTime_lt t n).1, (earlierTime_lt t n).1, hp _⟩

/-- The earlier ratio times converge in the ratio-time filter (`lm:bb555`). -/
private theorem tendsto_earlierRatioTime (γ : AppendixCExtension.Gamma) (t x : ℝ)
    (hp : ∀ (r : ℝ) (hrt : r < t) (z : ℝ), 0 < genericGreen γ r z t x hrt) :
    Tendsto (earlierRatioTime γ t x hp) atTop (genericRatioTimeFilter γ t t x) :=
  tendsto_comap_iff.2 (tendsto_earlierTime t)

/-- A realized speed gives the corresponding path-slope limit (`lm:bb555`). -/
private theorem tendsto_path_slope (t : ℝ) (X : BackwardPolymerPath t) (lam : ℝ)
    (hX : is_realized_generic_speed (genericWholePath t X) (-lam : ℝ)) :
    Tendsto (fun n => -(X ⟨earlierTime t n, (earlierTime_lt t n).1.le⟩ / earlierTime t n))
      atTop (𝓝 lam) := by
  let r : ℕ → BackwardPolymerTime 0 := fun n =>
    ⟨earlierTime t n, (earlierTime_lt t n).2.le, (earlierTime_lt t n).2⟩
  have hr : Tendsto r atTop (backwardPolymerTimeFilter 0) :=
    tendsto_comap_iff.2 (tendsto_earlierTime t)
  have h := (EReal.tendsto_coe.1 (hX.comp hr)).neg
  simpa only [neg_neg, Function.comp_def, genericWholePath, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, r, min_eq_left (earlierTime_lt t _).1.le] using h

universe u

-- Compact subsets of the measurable graph give Borel sets of good images.
private theorem ae_exists_of_map {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [PolishSpace β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ b ∂μ.map f, ∃ a, p a ∧ f a = b := by
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let g : α → α × β := fun a => (a, f a)
  have hg : Measurable g := measurable_id.prodMk hf
  let ρ := μ.map g
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let A : Set (α × β) := {q | q.1 ∉ N ∧ f q.1 = q.2}
  have hA : MeasurableSet A :=
    (hNm.compl.preimage measurable_fst).inter (measurableSet_eq_fun (hf.comp measurable_fst)
      measurable_snd)
  have hAone : ρ A = 1 := by
    rw [Measure.map_apply hg hA]
    have heq : g ⁻¹' A = Nᶜ := by
      ext a
      change (a ∉ N ∧ f a = f a) ↔ a ∉ N
      exact ⟨And.left, fun h => ⟨h, rfl⟩⟩
    rw [heq]
    exact (prob_compl_eq_one_iff hNm).2 hNzero
  obtain ⟨u, _, hu, hulim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hK (n : ℕ) : ∃ K, K ⊆ A ∧ IsCompact K ∧ u n < ρ K :=
    hA.exists_lt_isCompact_of_ne_top (measure_ne_top ρ A) (hAone ▸ (hu n).2)
  choose K hKA hKc hKu using hK
  let S : Set β := ⋃ n, Prod.snd '' K n
  have hS : MeasurableSet S :=
    MeasurableSet.iUnion fun n => ((hKc n).image continuous_snd).measurableSet
  have hone : μ.map f S = 1 := by
    let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    apply le_antisymm (prob_le_one)
    apply le_of_tendsto_of_tendsto hulim tendsto_const_nhds
    exact Eventually.of_forall fun n => (hKu n).le.trans (calc
      ρ (K n) ≤ ρ (Prod.snd ⁻¹' S) := measure_mono fun q hq =>
        mem_iUnion.2 ⟨n, q, hq, rfl⟩
      _ = μ.map f S := by
        rw [← Measure.map_apply measurable_snd hS, Measure.map_map measurable_snd hg]
        rfl)
  filter_upwards [(mem_ae_iff_prob_eq_one hS).2 hone] with b hb
  obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.1 hb
  exact ⟨q.1, Classical.byContradiction fun hn => (hKA n hq).1 (hN hn), (hKA n hq).2⟩

private theorem ae_of_completedMeasure_eq_one (μ : Measure HermiteSobolev.HDual)
    [IsProbabilityMeasure μ] {A : Set HermiteSobolev.HDual}
    (hA : @MeasurableSet _ (HermiteSobolev.completedSigma μ) A)
    (hone : HermiteSobolev.completedMeasure μ A = 1) :
    ∀ᵐ ω ∂μ, ω ∈ A := by
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure μ) :=
    ⟨(Measure.completion_apply μ Set.univ).trans measure_univ⟩
  exact (mem_ae_iff_prob_eq_one hA).2 hone

-- The full strict-time law gives equality on a countable dense evaluation set.
private theorem ae_original_green
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma) (μ : Measure HermiteSobolev.HDual)
    [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G)
    (hGeval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability)
    {p : HermiteSobolev.HDual → Prop} (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ γ ∂ν, ∃ ω, p ω ∧ GreensCDRP.sheGreen (Z ω) 1 = γ.1 := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense
    ↥GreensCDRP.strictTimeOrderedQuadruples
  let : Countable D := hDc.to_subtype
  let eval : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → D → ℝ :=
    fun g q => g q.1
  have heval : Measurable eval :=
    measurable_pi_iff.2 fun q => ContinuousMap.measurable_eval q.1
  let read : GreensCDRP.NormalizedGreenFunction → D → ℝ :=
    fun z q => eval (GreensCDRP.sheGreen z 1) q
  have hread : Measurable read := by
    apply measurable_pi_iff.2
    intro q
    exact measurable_const.mul (ContinuousMap.measurable_eval
      ((⟨q.1.1, (show q.1.1.1 < q.1.1.2.2.1 from q.1.2).le⟩, 1) : ↥GreensCDRP.timeOrderedQuadruples × ℝ))
  have hgm : Measurable (fun γ : AppendixCExtension.Gamma => eval γ.1) :=
    heval.comp measurable_fst
  have hmap : Measure.map (fun γ : AppendixCExtension.Gamma => eval γ.1) ν =
      μ.map (read ∘ Z) := by
    have h := (normalizedGreenField_identDistrib_of_whiteNoise μ M.probability
      W M.noise hW M.whiteNoise Z M.green hZ M.rnField).comp hread
    change ν.map (eval ∘ Prod.fst) = μ.map (read ∘ Z)
    rw [← Measure.map_map heval measurable_fst, hlaw, Measure.map_map heval hG, h.map_eq]
    congr 1
    funext ω q
    exact hGeval ω q.1
  -- A good original sample with matching dense evaluations has the same Green kernel.
  have ha := ae_exists_of_map (hread.comp hZ.1) hp
  rw [← hmap] at ha
  have hevent : ∀ᵐ γ ∂ν, ∃ ω, p ω ∧ read (Z ω) = eval γ.1 :=
    (hgm.quasiMeasurePreserving ν).ae ha
  filter_upwards [hevent] with γ hγ
  obtain ⟨ω, hω, heq⟩ := hγ
  refine ⟨ω, hω, ?_⟩
  have he : Set.EqOn (GreensCDRP.sheGreen (Z ω) 1) γ.1 D :=
    fun q hq => congrFun heq ⟨q, hq⟩
  exact ContinuousMap.ext fun q => he.closure (GreensCDRP.sheGreen (Z ω) 1).continuous
    γ.1.continuous (hD q)

-- The finite-speed event identifies the real pushforward with the realized path speed.
private theorem speed_law_eq_map {t : ℝ} (Q : BackwardPolymerLaw t)
    (hneg : AEMeasurable (fun X => -genericSpeedLimsup X)
      (genericWholeLaw t Q).toMeasure)
    (hfinite : ∀ᵐ X ∂(genericWholeLaw t Q).toMeasure,
      ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
        -genericSpeedLimsup X = (-v : ℝ)) :
    let slope := fun X : BackwardPolymerPath t =>
      (-genericSpeedLimsup (genericWholePath t X)).toReal
    AEMeasurable slope Q.toMeasure ∧ genericSpeedLaw t Q = Q.toMeasure.map slope ∧
    ∀ᵐ X ∂Q.toMeasure, is_realized_generic_speed (genericWholePath t X) (-slope X : ℝ) := by
  let μ := (genericWholeLaw t Q).toMeasure
  let g := fun X : C(ℝ, ℝ) => -genericSpeedLimsup X
  let h := fun X : C(ℝ, ℝ) => (g X).toReal
  have hw : Measurable (genericWholePath t) := (ContinuousMap.continuous_precomp _).measurable
  have hμ : μ = Q.toMeasure.map (genericWholePath t) := rfl
  have hm : AEMeasurable h μ := measurable_ereal_toReal.comp_aemeasurable hneg
  have hr : ∀ᵐ X ∂μ, (h X : EReal) = g X ∧
      is_realized_generic_speed X (-h X : ℝ) := by
    filter_upwards [hfinite] with X hX
    obtain ⟨v, hv, he⟩ := hX
    change g X = _ at he
    simp only [h, he, EReal.toReal_coe, neg_neg, hv, and_self]
  have hmap : genericSpeedLaw t Q = μ.map h := by
    ext A hA
    rw [genericSpeedLaw, genericSpeedPushforward,
      Measure.comap_apply _ EReal.measurableEmbedding_coe.injective
        (fun _ => EReal.measurableEmbedding_coe.measurableSet_image.mpr) _ hA,
      Measure.map_apply_of_aemeasurable hneg (EReal.measurableEmbedding_coe.measurableSet_image.mpr hA),
      Measure.map_apply_of_aemeasurable hm hA]
    apply measure_congr
    filter_upwards [hr] with X hX
    change (g X ∈ (fun a : ℝ => (a : EReal)) '' A) = (h X ∈ A)
    rw [← hX.1]
    exact propext (EReal.measurableEmbedding_coe.injective.mem_set_image)
  have hqp : Measure.QuasiMeasurePreserving (genericWholePath t) Q.toMeasure μ :=
    hμ ▸ hw.quasiMeasurePreserving Q.toMeasure
  refine ⟨hm.comp_quasiMeasurePreserving hqp, ?_, hqp.ae (hr.mono fun X hX => hX.2)⟩
  rw [hmap, hμ]
  exact AEMeasurable.map_map_of_aemeasurable (hμ ▸ hm) hw.aemeasurable

-- For each finite mesh, the points index separate fixed-endpoint comparisons:
-- crossing bounds the moving ratio by each endpoint ratio. The common path event
-- assembles those comparisons, and one-sided refinement yields the signed limits
-- `bb549` and `bb549.8`; this is the approved KE58 dense-bracket repair.
private theorem mixture_cell_limits {t : ℝ} (Q : BackwardPolymerLaw t)
    (slope L : BackwardPolymerPath t → ℝ) (D : Set ℝ) (hD : Dense D) (hDc : D.Countable)
    (hslope : ∀ᵐ X ∂Q.toMeasure, Tendsto
      (fun n => -(X ⟨earlierTime t n, (earlierTime_lt t n).1.le⟩ / earlierTime t n))
      atTop (𝓝 (slope X)))
    (hnoAtom : ∀ᵐ X ∂Q.toMeasure, ∀ a ∈ D, slope X ≠ a)
    (R : ℕ → ℝ → ℝ) (hcross : ∀ n, Monotone (R n))
    (hL : ∀ᵐ X ∂Q.toMeasure, Tendsto
      (fun n => R n (X ⟨earlierTime t n, (earlierTime_lt t n).1.le⟩)) atTop (𝓝 (L X)))
    (bminus bplus : ℝ → ℝ)
    (hpoint : ∀ a ∈ D, Tendsto (fun n => R n (-a * earlierTime t n))
      atTop (𝓝 (bminus a)))
    (hleft : ∀ a, Tendsto bminus (𝓝[<] a) (𝓝 (bminus a)))
    (hright : ∀ a, Tendsto bminus (𝓝[>] a) (𝓝 (bplus a))) :
    ∀ᵐ X ∂Q.toMeasure, bminus (slope X) ≤ L X ∧ L X ≤ bplus (slope X) := by
  classical
  -- Exhaust the dense comparison slopes by finite meshes.
  let : Countable D := hDc.to_subtype
  let : Nonempty D := hD.nonempty.to_subtype
  obtain ⟨d, hd⟩ := exists_surjective_nat D
  let mesh (m : ℕ) : Finset ℝ := (Finset.range (m + 1)).image fun j => (d j).1
  have hmesh (m : ℕ) : (↑(mesh m) : Set ℝ) ⊆ D := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
    exact (d j).2
  have hcommon (m : ℕ) : ∀ᵐ X ∂Q.toMeasure, ∀ a ∈ mesh m,
      (a ≤ slope X → bminus a ≤ L X) ∧ (slope X ≤ a → L X ≤ bminus a) := by
    filter_upwards [hslope, hnoAtom, hL] with X hX hXnoAtom hLX
    intro a ha
    have hAd := hmesh m ha
    have hA := hpoint a hAd
    have hne := hXnoAtom a hAd
    constructor
    · intro hle
      have hlt := hle.lt_of_ne hne.symm
      apply le_of_tendsto_of_tendsto hA hLX
      filter_upwards [hX.eventually (eventually_gt_nhds hlt)] with n hn
      apply hcross n
      have hneg := (earlierTime_lt t n).2
      exact ((div_lt_iff_of_neg hneg).1 (by linarith : X _ / earlierTime t n < -a)).le
    · intro hle
      have hlt := hle.lt_of_ne hne
      apply le_of_tendsto_of_tendsto hLX hA
      filter_upwards [hX.eventually (eventually_lt_nhds hlt)] with n hn
      apply hcross n
      have hneg := (earlierTime_lt t n).2
      exact ((lt_div_iff_of_neg hneg).1 (by linarith : -a < X _ / earlierTime t n)).le
  filter_upwards [ae_all_iff.2 hcommon] with X hX
  -- Approach the realized slope from within the meshes on each side.
  obtain ⟨u, _, hu, hulim⟩ := hD.exists_seq_strictMono_tendsto (slope X)
  obtain ⟨v, _, hv, hvlim⟩ := hD.exists_seq_strictAnti_tendsto (slope X)
  have hul : Tendsto u atTop (𝓝[<] slope X) :=
    tendsto_nhdsWithin_iff.2 ⟨hulim, Eventually.of_forall fun n => (hu n).1⟩
  have hvr : Tendsto v atTop (𝓝[>] slope X) :=
    tendsto_nhdsWithin_iff.2 ⟨hvlim, Eventually.of_forall fun n => (hv n).1⟩
  have hbracket (n : ℕ) : bminus (u n) ≤ L X ∧ L X ≤ bminus (v n) := by
    obtain ⟨j, hj⟩ := hd ⟨u n, (hu n).2⟩
    obtain ⟨k, hk⟩ := hd ⟨v n, (hv n).2⟩
    let m := max j k
    have hum : u n ∈ mesh m := Finset.mem_image.2
      ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)), congrArg Subtype.val hj⟩
    have hvm : v n ∈ mesh m := Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right _ _)), congrArg Subtype.val hk⟩
    exact ⟨(hX m (u n) hum).1 (hu n).1.le, (hX m (v n) hvm).2 (hv n).1.le⟩
  exact ⟨le_of_tendsto ((hleft (slope X)).comp hul) (Eventually.of_forall fun n => (hbracket n).1),
    ge_of_tendsto ((hright (slope X)).comp hvr) (Eventually.of_forall fun n => (hbracket n).2)⟩

private theorem point_slope_ratio_limit {γ : AppendixCExtension.Gamma} {t x y : ℝ}
    (hp : ∀ (r : ℝ) (hrt : r < t) (z : ℝ), 0 < genericGreen γ r z t x hrt)
    {z : GreensCDRP.NormalizedGreenFunction} (hz : GreensCDRP.sheGreen z 1 = γ.1)
    {b : SignedCocycle} {lam : equalSignDomain b} (hlam : is_point_busemann_limit z b lam) :
    Tendsto (fun n => genericPointRatio γ t y t x (earlierRatioTime γ t x hp n)
      (-lam.1 * earlierTime t n)) atTop (𝓝 (Real.exp (b lam.1 .minus ((t,x),(t,y))))) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let C := max (|t| + |x| + |y|) 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbox : ((t,x),(t,y)) ∈ ratioEndpointBox C := by
    change |t| ≤ C ∧ |x| ≤ C ∧ |t| ≤ C ∧ |y| ≤ C
    have hmax := le_max_left (|t| + |x| + |y|) (0 : ℝ)
    dsimp [C]
    exact ⟨by linarith [abs_nonneg x, abs_nonneg y],
      by linarith [abs_nonneg t, abs_nonneg y], by linarith [abs_nonneg x, abs_nonneg y],
      by linarith [abs_nonneg t, abs_nonneg x]⟩
  obtain ⟨R, δ, _, hδ, hcone⟩ := hlam C ε hC hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_earlierTime t).eventually (eventually_le_atBot R))
  refine ⟨N, fun n hn => ?_⟩
  have hr := (earlierTime_lt t n).2.ne
  have hchar : |-lam.1 * earlierTime t n / earlierTime t n + lam.1| < δ := by
    rw [mul_div_cancel_right₀ _ hr, neg_add_cancel, abs_zero]
    exact hδ
  obtain ⟨a, ⟨hrs, hrt, _, ha⟩, hnear⟩ :=
    hcone _ (hN n hn) _ hchar _ hbox
  rw [Real.dist_eq]
  have hx := congrArg (fun g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) =>
    g ⟨(earlierTime t n, -lam.1 * earlierTime t n, t, x), hrs⟩) hz
  have hy := congrArg (fun g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) =>
    g ⟨(earlierTime t n, -lam.1 * earlierTime t n, t, y), hrt⟩) hz
  change AppendixC.green z _ _ _ _ hrs = genericGreen γ _ _ _ _ hrs at hx
  change AppendixC.green z _ _ _ _ hrt = genericGreen γ _ _ _ _ hrt at hy
  simpa only [ha, hx, hy, genericPointRatio, earlierRatioTime, unsignedBusemann] using hnear

private theorem mixture_expectation {t : ℝ} {Q : BackwardPolymerLaw t}
    (b : SignedCocycle) (x y c : ℝ) (L slope : BackwardPolymerPath t → ℝ)
    (hL : Integrable L Q.toMeasure) (hE : ∫ X, L X ∂Q.toMeasure = c)
    (hm : AEMeasurable slope Q.toMeasure)
    (hlaw : genericSpeedLaw t Q = Q.toMeasure.map slope)
    (hweight : ∀ sig : BusemannSign,
      Measurable (fun a => Real.exp (b a sig ((t,x),(t,y)))))
    (hbound : ∀ᵐ X ∂Q.toMeasure, Real.exp (b (slope X) .minus ((t,x),(t,y))) ≤ L X ∧
      L X ≤ Real.exp (b (slope X) .plus ((t,x),(t,y)))) :
    (genericSpeedMixture t Q b .minus x y ≤ ENNReal.ofReal c ∧
      ENNReal.ofReal c ≤ genericSpeedMixture t Q b .plus x y) ∧
    Integrable (fun a => Real.exp (b a .minus ((t,x),(t,y)))) (genericSpeedLaw t Q) ∧
      genericSpeedMixture t Q b .minus x y < ⊤ := by
  have hnonneg : 0 ≤ᵐ[Q.toMeasure] L := hbound.mono fun X hX =>
    (Real.exp_pos (b (slope X) .minus ((t,x),(t,y)))).le.trans hX.1
  have hmix (sig : BusemannSign) :
      genericSpeedMixture t Q b sig x y =
        ∫⁻ X, ENNReal.ofReal (Real.exp (b (slope X) sig ((t,x),(t,y)))) ∂Q.toMeasure := by
    rw [genericSpeedMixture, hlaw]
    exact lintegral_map' (hweight sig).ennreal_ofReal.aemeasurable hm
  have hval : ∫⁻ X, ENNReal.ofReal (L X) ∂Q.toMeasure = ENNReal.ofReal c := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL hnonneg, hE]
  have hlo : genericSpeedMixture t Q b .minus x y ≤ ENNReal.ofReal c := by
    rw [hmix, ← hval]
    exact lintegral_mono_ae (hbound.mono fun X hX => ENNReal.ofReal_le_ofReal hX.1)
  have hup : ENNReal.ofReal c ≤ genericSpeedMixture t Q b .plus x y := by
    rw [hmix, ← hval]
    exact lintegral_mono_ae (hbound.mono fun X hX => ENNReal.ofReal_le_ofReal hX.2)
  have hfin := hlo.trans_lt ENNReal.ofReal_lt_top
  have hin : Integrable (fun a => Real.exp (b a .minus ((t,x),(t,y)))) (genericSpeedLaw t Q) :=
    ⟨(hweight .minus).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).2 hfin⟩
  exact ⟨⟨hlo, hup⟩, hin, hfin⟩

-- The dependency types retain their named premises from the approved interfaces.
set_option linter.unusedVariables false in
/-- The signed speed-mixture bounds `bb555` of `lm:bb555`, using the supplied Green readout.
The KE58 dense-bracket repair obtains the `bb549` and `bb549.8` signed bounds from
fixed endpoint comparisons and one-sided limits. The expectation step is Q132 for
the generic Green-cocycle pair under KE59 and KM-E14, followed by L¹ convergence.
This form assumes `generic_speed_law_properties_provider` (KM-PROVE-MAIN-SPEED-LAW),
`generic_ratio_martingale_convergence_provider` (KM-PROVE-MAIN-GENERIC-RATIO),
`generic_ratio_expectation_provider` (KM-PROVE-MAIN-RATIO-EXPECTATION), and
`stationary_extension_green_marginal` (KM-PROVE-MAIN-GREEN-MARGINAL). -/
theorem generic_speed_mixture_bounds_provider_of_deps
    (h_generic_speed_law_properties_provider : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (M : AppendixCExtension.SHEModel Ω)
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
    (h_generic_ratio_martingale_convergence_provider : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (M : AppendixCExtension.SHEModel Ω)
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
    (h_generic_ratio_expectation_provider : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ (s x t y : ℝ) (r : GenericRatioTime γ t s x),
            Integrable (genericRatioMartingale γ t y s x r) (Q s x).toMeasure ∧
            (∫ X, genericRatioMartingale γ t y s x r X ∂(Q s x).toMeasure) =
              Real.exp (genericCocycle γ s x t y))
    (h_stationary_extension_green_marginal : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
        Measurable G ∧
        (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
          G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
        Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
          Measure.map G M.probability)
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
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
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
            genericSpeedMixture t (Q t x) (genericBusemannReadout F γ) .minus x y < ⊤ := by
  classical
  let : IsProbabilityMeasure Pnoise.1 := Pnoise.property.1
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨F, hFm, hF⟩ := hB.2.2.1
  -- Transfer crossing, point limits, and signed slope properties together.
  obtain ⟨A, hAm, hAone, hA⟩ :=
    green_crossing_provider Pnoise.1 W hW Z hZ
  obtain ⟨Bset, hBm, hBone, hBset⟩ :=
    (original_busemann_properties_provider ι Pnoise W hW hrecall Z hZ B hB).2.2.2
  obtain ⟨C, hCm, hCone, hC⟩ :=
    point_busemann_limits_provider ι Pnoise W hW hrecall Z hZ B hB
  obtain ⟨D, hDm, hDone, hD⟩ :=
    exceptional_slopes_countable_event ι Pnoise W hW hrecall Z hZ B hB
  have ha : ∀ᵐ ω ∂Pnoise.1, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hAone
  have hb := ae_of_completedMeasure_eq_one Pnoise.1 hBm hBone
  have hc := ae_of_completedMeasure_eq_one Pnoise.1 hCm hCone
  have hd := ae_of_completedMeasure_eq_one Pnoise.1 hDm hDone
  obtain ⟨G, hG, hGeval, hlaw⟩ :=
    h_stationary_extension_green_marginal M P ν hν
  have hgreen := ae_original_green M ν Pnoise.1 W hW Z hZ G hG hGeval hlaw
    (ha.and (hb.and (hc.and hd)))
  obtain ⟨Es, hEsm, hEsone, hEs⟩ := h_generic_speed_law_properties_provider M P hP ν hν
  obtain ⟨Er, hErm, hErone, hEr⟩ :=
    h_generic_ratio_martingale_convergence_provider M P hP ν hν
  obtain ⟨Ee, hEem, hEeone, hEe⟩ := h_generic_ratio_expectation_provider M P hP ν hν
  have hsae : ∀ᵐ γ ∂ν, γ ∈ Es := (mem_ae_iff_prob_eq_one hEsm).2 hEsone
  have hrae : ∀ᵐ γ ∂ν, γ ∈ Er := (mem_ae_iff_prob_eq_one hErm).2 hErone
  have heae : ∀ᵐ γ ∂ν, γ ∈ Ee := (mem_ae_iff_prob_eq_one hEem).2 hEeone
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp
    (hgreen.and (hsae.and (hrae.and heae))))
  refine ⟨F, hFm, hF, Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).2 hNzero, ?_⟩
  intro γ hγ Q hQ
  have hgood := Classical.byContradiction fun hn => hγ (hN hn)
  obtain ⟨⟨ω, ⟨hωA, hωB, hωC, hωD⟩, hZγ⟩, hγs, hγr, hγe⟩ := hgood
  have hphys (r z t y : ℝ) (hrt : r < t) :
      genericGreen γ r z t y hrt = AppendixC.green (Z ω) r z t y hrt :=
    (congrArg (fun g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) =>
      g ⟨(r,z,t,y), hrt⟩) hZγ).symm
  have hread : genericBusemannReadout F γ = B ω := by
    rw [hF ω, genericBusemannReadout]
    apply congrArg F
    funext q
    exact hphys _ _ _ _ _
  have horder := (hBset ω hωB).2.1
  have hside := (hBset ω hωB).2.2.2.1
  have hweight (t x y : ℝ) (hxy : x < y) (sig : BusemannSign) :
      Measurable (fun lam => Real.exp (B ω lam sig ((t,x),(t,y)))) := by
    apply Real.continuous_exp.measurable.comp
    apply Monotone.measurable
    apply monotone_iff_forall_lt.2
    intro a b hab
    obtain ⟨h₁, h₂, h₃, _, _, _⟩ := horder t x y a b hxy hab
    cases sig
    · exact h₁.trans h₂
    · exact h₂.trans h₃
  rw [hread]
  refine ⟨fun t x y hxy sig => (hweight t x y hxy sig).ennreal_ofReal, ?_⟩
  have hbounds (t x y : ℝ) (hxy : x < y) :=
    show (genericSpeedMixture t (Q t x) (B ω) .minus x y ≤
        ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ∧
      ENNReal.ofReal (Real.exp (genericCocycle γ t x t y)) ≤
        genericSpeedMixture t (Q t x) (B ω) .plus x y) ∧
      Integrable (fun lam => Real.exp (B ω lam .minus ((t,x),(t,y))))
        (genericSpeedLaw t (Q t x)) ∧ genericSpeedMixture t (Q t x) (B ω) .minus x y < ⊤ from by
    have hp := fun r hrt z => (hEr γ hγr).1 r t hrt z x
    let r := earlierRatioTime γ t x hp
    let R := fun n => genericPointRatio γ t y t x (r n)
    have hr := tendsto_earlierRatioTime γ t x hp
    obtain ⟨hneg, hfinite, _, _⟩ := hEs γ hγs Q hQ t x
    obtain ⟨hm, hspeed, hreal⟩ := speed_law_eq_map (Q t x) hneg hfinite
    let slope := fun X : BackwardPolymerPath t => (-genericSpeedLimsup (genericWholePath t X)).toReal
    have hslope := hreal.mono fun X hX => tendsto_path_slope t X (slope X) hX
    obtain ⟨_, _, L, hL, hLae, _, hLone⟩ := (hEr γ hγr).2 Q hQ t y t x
    have hcross (n : ℕ) : Monotone (R n) := monotone_iff_forall_lt.2 fun a b hab => by
      obtain ⟨qa, qb, ⟨hs, ht, _, hqa⟩, ⟨hs', ht', _, hqb⟩, hlt⟩ :=
        hA ω hωA x y hxy (r n).1 t (r n).2.1 a b hab
      simpa only [hqa, hqb, R, genericPointRatio, hphys] using hlt.le
    -- Exclude the countable speed atoms and the jumps of the signed field.
    have hatoms := Measure.countable_meas_level_set_pos₀ hm.nullMeasurable
    let good : Set ℝ := (exceptionalSlopes (B ω) ∪ {a | 0 < (Q t x).toMeasure {X | slope X = a}})ᶜ
    obtain ⟨meshSlopes, hsub, hcount, hdense⟩ :=
      (((hD ω hωD).union hatoms).dense_compl ℝ).exists_countable_dense_subset
    have hpoint (a : ℝ) (ha : a ∈ meshSlopes) : Tendsto
        (fun n => R n (-a * earlierTime t n)) atTop
        (𝓝 (Real.exp (B ω a .minus ((t,x),(t,y))))) := by
      have hg : a ∈ good := hsub ha
      obtain ⟨hla, hpa⟩ := (hC ω hωC).2 a (fun he => hg (Or.inl he))
      exact point_slope_ratio_limit hp hZγ hpa
    let : Countable meshSlopes := hcount.to_subtype
    have hnull (a : meshSlopes) : ∀ᵐ X ∂(Q t x).toMeasure, slope X ≠ a.1 := by
      have hg : a.1 ∈ good := hsub a.2
      have hz : (Q t x).toMeasure {X | slope X = a.1} = 0 :=
        le_antisymm (le_of_not_gt fun hp => hg (Or.inr hp)) bot_le
      exact ae_iff.2 (by simpa only [not_ne_iff] using hz)
    have hnoAtom : ∀ᵐ X ∂(Q t x).toMeasure, ∀ a ∈ meshSlopes, slope X ≠ a :=
      (ae_all_iff.2 hnull).mono fun X hX a ha => hX ⟨a, ha⟩
    -- Crossing and the one-sided limits yield the pathwise signed bounds.
    have hbound := mixture_cell_limits (Q t x) slope L meshSlopes hdense hcount hslope hnoAtom R hcross
      (hLae.mono fun X hX => hX.comp hr) _ _ hpoint
      (fun a => Real.continuous_exp.continuousAt.tendsto.comp (hside t x t y a .minus).1)
      (fun a => Real.continuous_exp.continuousAt.tendsto.comp (hside t x t y a .minus).2)
    -- Q132 identifies the expectation, using L¹ convergence on the same paths.
    have hE (n : ℕ) := (hEe γ hγe).2 Q hQ t x t y (r n)
    let c := Real.exp (genericCocycle γ t x t y)
    have hdist (n : ℕ) : |c - ∫ X, L X ∂(Q t x).toMeasure| ≤
        ∫ X, |genericRatioMartingale γ t y t x (r n) X - L X| ∂(Q t x).toMeasure := by
      rw [show c = _ from (hE n).2.symm, ← integral_sub (hE n).1 hL]
      exact abs_integral_le_integral_abs
    have heq : ∫ X, L X ∂(Q t x).toMeasure = c := by
      have hzero := ge_of_tendsto (hLone.comp hr) (Eventually.of_forall hdist)
      exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hzero (abs_nonneg _)))).symm
    exact mixture_expectation (B ω) x y c L slope hL heq hm hspeed (hweight t x y hxy) hbound
  exact ⟨fun t x y hxy => (hbounds t x y hxy).1, fun t x y hxy => (hbounds t x y hxy).2⟩

end KPZErgodicity

end
