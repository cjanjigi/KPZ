module

public import KPZErgodicity.Main.Provider.HeightTuple.BusemannHeightTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import KPZHorizon.Frozen.SHE.InvariantHeight.HeightSlopeState
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import GreensCDRP.Topology.Provider.CKPZTopologyEq

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity KPZErgodicity.AppendixC PathLaws.Queues
open scoped Topology NNReal ENNReal

namespace KPZHorizon
private def linearTail (f : C(ℝ, ℝ)) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ |x| →
    |f x - d * x| ≤ (1 / ((m : ℝ) + 1)) * |x|
private theorem measurable_linearTail (d : ℝ) : MeasurableSet {f : C(ℝ, ℝ) | linearTail f d} := by
  -- Express each uniform tail bound as an intersection of closed evaluation bounds.
  let T (m N : ℕ) := {f : C(ℝ, ℝ) | ∀ x : ℝ, (N : ℝ) ≤ |x| →
    |f x - d * x| ≤ (1 / ((m : ℝ) + 1)) * |x|}
  have hc (m N : ℕ) : IsClosed (T m N) := by
    have he : T m N = ⋂ x : {x : ℝ // (N : ℝ) ≤ |x|},
        {f : C(ℝ, ℝ) | |f x.1 - d * x.1| ≤ (1 / ((m : ℝ) + 1)) * |x.1|} := by
      ext f
      simp only [T, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun x => isClosed_le
      ((continuous_eval_const x.1).sub continuous_const).abs continuous_const
  have he : {f : C(ℝ, ℝ) | linearTail f d} = ⋂ m : ℕ, ⋃ N : ℕ, T m N := by
    ext f
    simp only [linearTail, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, T]
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => (hc m N).measurableSet
private theorem slope_of_linearTail (f : C(ℝ, ℝ)) (d : ℝ) (h : linearTail f d) :
    height_drift_condition f d := by
  -- Uniform linear tails give the required limits along both rays.
  have ha {X : Type} (l : Filter X) (x : X → ℝ) (hx : Tendsto (fun n => |x n|) l atTop)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, |f (x n) - d * x n| / |x n| < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    filter_upwards [hx.eventually (eventually_ge_atTop (N : ℝ)),
      hx.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hn'
    exact ((div_le_iff₀ hn').mpr (hN _ hn)).trans_lt hm
  have hlabs : Tendsto (fun x : NegativeReal => |(x : ℝ)|) negativeInfinity atTop :=
    (tendsto_neg_atBot_atTop.comp (tendsto_comap :
      Tendsto (fun x : NegativeReal => (x : ℝ)) negativeInfinity atBot)).congr'
      (Eventually.of_forall fun x => (abs_of_neg x.2).symm)
  have hrabs : Tendsto (fun x : PositiveReal => |(x : ℝ)|) positiveInfinity atTop :=
    (tendsto_comap : Tendsto (fun x : PositiveReal => (x : ℝ)) positiveInfinity atTop).congr'
      (Eventually.of_forall fun x => (abs_of_pos x.2).symm)
  have hL : Tendsto (fun x : NegativeReal => f x / |(x : ℝ)|) negativeInfinity (𝓝 (-d)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha negativeInfinity Subtype.val hlabs ε hε] with x hx
    rw [Real.dist_eq, show f x / |(x : ℝ)| - -d = (f x - d * x) / |(x : ℝ)| by
      rw [abs_of_neg x.2]; field_simp [x.2.ne]; ring, abs_div, abs_abs]
    exact hx
  have hR : Tendsto (fun x : PositiveReal => f x / (x : ℝ)) positiveInfinity (𝓝 d) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha positiveInfinity Subtype.val hrabs ε hε] with x hx
    rw [Real.dist_eq, show f x / (x : ℝ) - d = (f x - d * x) / (x : ℝ) by
      field_simp [x.2.ne'], abs_div]
    exact hx
  -- Convert the ray limits to the three cases of the height drift condition.
  refine ⟨fun hd => ⟨?_, hR⟩, fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
  · have he := (hL.eventually (gt_mem_nhds (neg_lt_zero.mpr hd))).mono fun _ hx =>
      EReal.coe_le_coe_iff.mpr hx.le
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt (EReal.coe_lt_coe_iff.mpr hd)
  · rwa [abs_of_neg hd]
  · have he := (hR.eventually (gt_mem_nhds hd)).mono fun _ hx =>
      EReal.coe_le_coe_iff.mpr hx.le
    exact (limsup_le_of_le (by isBoundedDefault) he).trans_lt
      (EReal.coe_lt_coe_iff.mpr (abs_pos.mpr hd.ne))
  · apply (limsup_le_iff').mpr
    intro y hy
    obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
    have he := ha (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) Subtype.val
      tendsto_comap ε (EReal.coe_lt_coe_iff.mp hε)
    filter_upwards [he] with x hx
    rw [hd, zero_mul, sub_zero] at hx
    apply le_trans _ hεy.le
    exact EReal.coe_le_coe_iff.mpr
      ((div_le_div_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hx.le)

private noncomputable def scaledPinnedHeight (β : PositiveTemperature)
    (p : HeightState) : PinnedPath :=
  ⟨⟨fun x => p.1.1 (β.1 ^ 2 * x) / β.1,
      (p.1.2.1.comp (continuous_const.mul continuous_id)).div_const _⟩, by
    change p.1.1 (β.1 ^ 2 * 0) / β.1 = 0
    rw [mul_zero, p.2, zero_div]⟩
private theorem measurable_scaledPinnedHeight (β : PositiveTemperature) :
    Measurable (scaledPinnedHeight β) := by
  have hc : Continuous (fun p : HeightProfile => (⟨p.1, p.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change GreensCDRP.ckpzTopology ≤ _
    rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((ContinuousMap.measurable_eval (β.1 ^ 2 * x)).comp hc.measurable).comp
    measurable_subtype_coe).div_const _

private theorem scaled_linearTail
    (β : PositiveTemperature) (d c : ℝ) (b : ℝ → ℝ) (f : C(ℝ, ℝ))
    (hf : ∀ x, f x = (b (β.1 ^ 2 * x) - c) / β.1)
    (hg : Tendsto (fun x : {x : ℝ // x ≠ 0} =>
      ENNReal.ofReal (|x.1|⁻¹ * |b x.1 - (d / β.1) * x.1|))
      (comap (fun x => |(x : ℝ)|) atTop) (𝓝 0)) : linearTail f d := by
  -- Split the error between the rescaled growth error and the fixed anchor.
  intro m
  let ε := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let δ := ε / (2 * β.1)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos β.2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp (hg.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))))
  let a := β.1 ^ 2
  have ha : 0 < a := pow_pos β.2 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (R / a) (|c| / (β.1 * (ε / 2)))) 1)
  refine ⟨N, fun x hx => ?_⟩
  have hmax := hN.le.trans hx
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ((le_max_right _ _).trans hmax))
  have hin : R ≤ |a * x| := by
    rw [abs_mul, abs_of_pos ha, mul_comm]
    exact (div_le_iff₀ ha).mp ((le_max_left _ _).trans ((le_max_left _ _).trans hmax))
  have he := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hR _ hin ⟨a * x, mul_ne_zero ha.ne' hx0⟩ rfl)
  have he' : |b (a * x) - (d / β.1) * (a * x)| ≤ (ε * β.1 / 2) * |x| := by
    have hediv : |b (a * x) - (d / β.1) * (a * x)| / |a * x| < δ := by
      rw [div_eq_mul_inv, mul_comm]
      exact he
    have hm := ((div_lt_iff₀ (abs_pos.mpr (mul_ne_zero ha.ne' hx0))).mp hediv).le
    rw [abs_mul, abs_of_pos ha] at hm
    have heq : δ * (a * |x|) = (ε * β.1 / 2) * |x| := by
      dsimp only [δ, a]; field_simp [β.2.ne']
    rwa [heq] at hm
  have hconst : |c| ≤ β.1 * (ε / 2) * |x| := by
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos β.2 (half_pos hε))).mp
      ((le_max_right _ _).trans ((le_max_left _ _).trans hmax))
  rw [hf, show (b (a * x) - c) / β.1 - d * x =
      ((b (a * x) - (d / β.1) * (a * x)) - c) / β.1 by
        field_simp [a, β.2.ne']; ring,
    abs_div, abs_of_pos β.2]
  apply (div_le_iff₀ β.2).mpr
  exact (abs_sub _ _).trans (by linarith only [he', hconst])

/-- H `thm:Busedrift` and KH-E2. Rescale the unit height law using
`busemann_anchored_spatial_growth` at each fixed time and transfer time shifts
from `busemann_height_tuple_stationary_totally_ergodic` through the measurable factor. -/
theorem exists_scaled_busemann_height_path_factor
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ) :
    let Q₁ := busemannHeightTuplePathLaw P.1 B (fun i => lam i / β.1)
    ∃ L : (ℝ → HeightTuple k) → (ℝ → HeightSlopeState lam), Measurable L ∧
      (∀ t : ℝ, ∀ᵐ p ∂Q₁, ∀ (x : ℝ) (i : Fin k),
        (L p t).1 i x = (p (β.1 ^ 4 * t) i).1.1 (β.1 ^ 2 * x) / β.1) ∧
      (∀ r : ℝ, ∀ᵐ p ∂Q₁, L (tupleTimeShift (β.1 ^ 4 * r) p) = tupleTimeShift r (L p)) ∧
      IsProbabilityMeasure (Q₁.map L) ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) (Q₁.map L) (Q₁.map L)) ∧
      ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (Q₁.map L) := by
  classical
  intro Q₁
  -- Use the unit-temperature stationary and totally ergodic path law.
  let d := fun i : Fin k => lam i / β.1
  obtain ⟨hdom, _, hprob, hshift, herg, _⟩ :=
    busemann_height_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB k d
  let p₀ : Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) :=
    HermiteSobolev.completedMeasure P.1
  let : p₀.IsComplete := Measure.completion.isComplete P.1
  let M := BusemannTupleSample P.1 B d
  let pM := busemannTupleSampleMeasure P.1 B d
  have hmDom : MeasurableSet {ω : NullMeasurableSpace HermiteSobolev.HDual P.1 |
      B ω ∈ busemannTupleDomain d} := by
    have hnull : p₀ {ω | ¬B ω ∈ busemannTupleDomain d} = 0 := ae_iff.mp hdom
    exact (measurableSet_of_null hnull).of_compl
  have hpmap : pM.map (Subtype.val : M → NullMeasurableSpace HermiteSobolev.HDual P.1) = p₀ := by
    change (p₀.comap (Subtype.val : M → NullMeasurableSpace HermiteSobolev.HDual P.1)).map
      Subtype.val = p₀
    exact (map_comap_subtype_coe hmDom p₀).trans (Measure.restrict_eq_self_of_ae_mem hdom)
  let _ : MeasurableSpace SignedCocycle := signedCocycleSigma
  let sample (ω : M) := busemannTupleState d ⟨B ω.1, ω.2⟩
  have hBm : Measurable (fun ω : NullMeasurableSpace HermiteSobolev.HDual P.1 => B ω) := hB.1
  have hmSample : Measurable sample := (busemannTupleState_measurable d).comp
    ((hBm.comp measurable_subtype_coe).subtype_mk)
  let H (p : ℝ → Fin k → AppendixCExtension.State) (t : ℝ) (i : Fin k) :=
    logDensityState (p t i)
  have hH : Measurable H := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hQ : Q₁ = pM.map (H ∘ sample) := Measure.map_map hH hmSample
  -- A pinned linear tuple extends the readout across the measurable complement of the slope guard.
  let S := {p : HeightTuple k | ∀ i, linearTail (scaledPinnedHeight β (p i)).1 (lam i)}
  have hSm : MeasurableSet S := by
    have he : S = ⋂ i, (fun p : HeightTuple k => (scaledPinnedHeight β (p i)).1) ⁻¹'
        {f | linearTail f (lam i)} := by
      ext p
      simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_linearTail (lam i)).preimage
      (measurable_subtype_coe.comp ((measurable_scaledPinnedHeight β).comp (measurable_pi_apply i)))
  let F₀ (i : Fin k) : PinnedPath := ⟨⟨fun x => lam i * x, continuous_const.mul continuous_id⟩, mul_zero _⟩
  have hF₀ (i : Fin k) : linearTail (F₀ i).1 (lam i) := by
    intro m
    refine ⟨0, fun x _ => ?_⟩
    change |lam i * x - lam i * x| ≤ (1 / ((m : ℝ) + 1)) * |x|
    simp only [sub_self, abs_zero]; positivity
  let F (p : HeightTuple k) := if p ∈ S then fun i => scaledPinnedHeight β (p i) else F₀
  have hF : Measurable F := (Measurable.of_eval fun i =>
    (measurable_scaledPinnedHeight β).comp (measurable_pi_apply i)).piecewise hSm measurable_const
  have hSlope (p : HeightTuple k) (i : Fin k) : height_drift_condition (F p i).1 (lam i) := by
    by_cases hp : p ∈ S
    · exact slope_of_linearTail _ _ (by simpa only [F, ite_eq_left hp] using hp i)
    · exact slope_of_linearTail _ _ (by simpa only [F, ite_eq_right hp] using hF₀ i)
  let J (p : HeightTuple k) : HeightSlopeState lam := ⟨F p, hSlope p⟩
  let L (p : ℝ → HeightTuple k) (t : ℝ) := J (p (β.1 ^ 4 * t))
  have hLm : Measurable L := Measurable.of_eval fun t =>
    hF.subtype_mk.comp (measurable_pi_apply (β.1 ^ 4 * t))
  -- Transfer anchored spatial growth through the sample law at each fixed time.
  have hS (t : ℝ) : ∀ᵐ p ∂Q₁, p (β.1 ^ 4 * t) ∈ S := by
    rw [hQ]
    apply (ae_map_iff (hH.comp hmSample).aemeasurable
      (hSm.preimage (measurable_pi_apply (β.1 ^ 4 * t)))).2
    have hgrowth := busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB
    have hadd := original_noise_busemann_additivity P.1 W Z B hB
    change ∀ᵐ _ω ∂p₀, _ at hgrowth hadd
    rw [← hpmap] at hgrowth hadd
    filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable hgrowth,
      ae_of_ae_map measurable_subtype_coe.aemeasurable hadd] with ω hg ha
    intro i
    let s := β.1 ^ 4 * t
    let b (x : ℝ) := B ω.1 (d i) .minus ((0, 0), (s, x))
    apply scaled_linearTail β (lam i) (b 0) b _ ?_ (hg s (d i) .minus)
    intro x
    have he := ha (d i) .minus 0 0 s 0 s (β.1 ^ 2 * x)
    change Real.log (Real.exp (B ω.1 (d i) .minus ((s, 0), (s, β.1 ^ 2 * x)))) / β.1 = _
    rw [Real.log_exp, show B ω.1 (d i) .minus ((s, 0), (s, β.1 ^ 2 * x)) =
      b (β.1 ^ 2 * x) - b 0 from eq_sub_of_add_eq' he]
  have hL (t : ℝ) : ∀ᵐ p ∂Q₁, ∀ (x : ℝ) (i : Fin k),
      (L p t).1 i x = (p (β.1 ^ 4 * t) i).1.1 (β.1 ^ 2 * x) / β.1 := by
    filter_upwards [hS t] with p hp x i
    change F (p (β.1 ^ 4 * t)) i x = _
    rw [show F (p (β.1 ^ 4 * t)) i = scaledPinnedHeight β (p (β.1 ^ 4 * t) i) by
      simp only [F, ite_eq_left hp]]
    rfl
  -- The deterministic time change intertwines all time shifts.
  have hcomm (r : ℝ) : ∀ᵐ p ∂Q₁,
      L (tupleTimeShift (β.1 ^ 4 * r) p) = tupleTimeShift r (L p) :=
    Eventually.of_forall fun p => funext fun t => by
      change J (p (β.1 ^ 4 * t + β.1 ^ 4 * r)) = J (p (β.1 ^ 4 * (t + r)))
      rw [mul_add]
  have hTm (r : ℝ) : Measurable (tupleTimeShift (X := HeightSlopeState lam) r) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  let : IsProbabilityMeasure Q₁ := hprob
  -- Transfer probability, invariance and ergodicity through the measurable factor.
  refine ⟨L, hLm, hL, hcomm,
    (Measure.isProbabilityMeasure_map_iff hLm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · intro r
    exact ErgodicTheory.measurePreserving_ae_factor _ _ _ L
      (hshift (β.1 ^ 4 * r)) (hTm r) hLm (hcomm r)
  · intro r hr
    exact ErgodicTheory.ergodic_ae_factor _ _ _ L
      (herg (β.1 ^ 4 * r) (mul_ne_zero (pow_ne_zero _ β.2.ne') hr)) (hTm r) hLm (hcomm r)

end KPZHorizon

end
