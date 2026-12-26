module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreen
public import PathLaws.Frozen.KS.Spaces.XBorel
public import Mathlib.MeasureTheory.Integral.Prod
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedContinuous
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.ShockCenter.ShockZeroContinuous
public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.ShockCenter.ShockCenterAddConstant
public import PathLaws.Frozen.KS.ShockCenter.RepresentsShockCenter
public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGapSpec
public import PathLaws.Frozen.KS.Spaces.SpatialCenterX0
public import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec
public import PathLaws.Frozen.KS.TiltedShockLaw.ShockTriple
public import PathLaws.Frozen.KS.TiltedShockLaw.IsShockCrossing
public import Mathlib.Topology.UniformSpace.Uniformizable


@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

local notation "Pair" => (HeightProfile × HeightProfile)

private theorem continuous_heightPath :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ TopologicalSpace.induced _ _
  rw [ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

local notation "FutureGreen" => C(BrownianFutureGreenDomain 0, ℝ)

local instance : LocallyCompactSpace ↥strictTimeOrderedQuadruples :=
  (show IsOpen strictTimeOrderedQuadruples from
    isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace

local instance : LocallyCompactSpace (BrownianFutureGreenDomain 0) :=
  (show IsClosed {p : ↥strictTimeOrderedQuadruples | 0 ≤ p.1.1} from
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

set_option linter.unusedVariables false in
/-- The positive-time KPZ convolution used in S, `lem:idempotence`, gives a measurable
readout of pairs in 𝒳(θ) from the initial pair and the common future Green field.
The readout returns a profile pair only on the Borel locus of valid coordinates. -/
theorem exists_evolved_pair_readout (θ : Ioi (0 : ℝ)) (t : ℝ) (ht : 0 < t) :
    ∃ R : Pair × FutureGreen → (X θ ⊕ Unit), Measurable R ∧
      ∀ (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
        (hH : is_physical_evolution z H) (p : Pair)
        (hq : (H (p.1, ⟨(0, t), ht.le⟩), H (p.2, ⟨(0, t), ht.le⟩)) ∈ X θ),
        R (p, brownianFutureGreen z 0) =
          Sum.inl ⟨(H (p.1, ⟨(0, t), ht.le⟩), H (p.2, ⟨(0, t), ht.le⟩)), hq⟩ := by
  classical
  let k (x : ℚ) (a : (HeightProfile × FutureGreen) × ℝ) :=
    a.1.2 ⟨⟨(0, a.2, t, x), ht⟩, le_rfl⟩ * Real.exp (a.1.1.1 a.2)
  have mk (x : ℚ) : Measurable (k x) := by
    have hq : Continuous (fun y : ℝ => (⟨⟨(0, y, t, (x : ℝ)), ht⟩, le_rfl⟩ :
        BrownianFutureGreenDomain 0)) :=
      ((continuous_const.prodMk (continuous_id.prodMk
        (continuous_const.prodMk continuous_const))).subtype_mk _).subtype_mk _
    exact (Continuous.measurable ((continuous_snd.comp continuous_fst).eval
      (hq.comp continuous_snd))).mul
      (((continuous_heightPath.comp (continuous_fst.comp continuous_fst)).eval
        continuous_snd).measurable.exp)
  let read (a : HeightProfile × FutureGreen) (x : ℚ) : EReal :=
    if Integrable (fun y => k x (a, y)) ∧ 0 < (∫ y, k x (a, y)) then
      (Real.log (∫ y, k x (a, y)) : ℝ) else ⊤
  have mr : Measurable read := by
    apply Measurable.of_eval
    intro x
    have hi := ((mk x).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact Measurable.ite
      ((measurableSet_integrable (μ := volume) (mk x).stronglyMeasurable).inter
        (measurableSet_lt measurable_const hi))
      ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp hi.log) measurable_const
  let coordinates (f : HeightProfile) (x : ℚ) : EReal := f.1 x
  let : PolishSpace HeightProfile := ckpz_topology_polish.2
  have he : MeasurableEmbedding coordinates := by
    apply Continuous.measurableEmbedding
    · exact continuous_pi fun x => EReal.continuous_coe_iff.mpr
        (continuous_heightPath.eval continuous_const)
    · intro f g hfg
      apply Subtype.ext
      funext y
      exact Rat.denseRange_cast.induction_on y (isClosed_eq f.2.1 g.2.1)
        (fun x => EReal.coe_injective (congrFun hfg x))
  let e : X θ → (ℚ → EReal) × (ℚ → EReal) := fun p =>
    (coordinates p.1.1, coordinates p.1.2)
  have hX : MeasurableSet (X θ) := X_borel θ
  have he' : MeasurableEmbedding e :=
    (he.prodMap he).comp (MeasurableEmbedding.subtype_coe hX)
  let r (p : Pair × FutureGreen) := (read (p.1.1, p.2), read (p.1.2, p.2))
  have hR : Measurable r := (mr.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).prodMk (mr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let R := Function.extend e Sum.inl (fun _ => Sum.inr ())
  have hsome : Measurable (Sum.inl : X θ → (X θ ⊕ Unit)) := measurable_inl
  refine ⟨R ∘ r, (he'.measurable_extend hsome measurable_const).comp hR, ?_⟩
  intro z H hH p hq
  let q : X θ := ⟨_, hq⟩
  have hread (f : HeightProfile) (x : ℚ) :
      read (f, brownianFutureGreen z 0) x = coordinates (H (f, ⟨(0, t), ht.le⟩)) x := by
    have h := hH.2.1 f 0 t ht x
    change Integrable (fun y => k x ((f, brownianFutureGreen z 0), y)) ∧
      0 < (∫ y, k x ((f, brownianFutureGreen z 0), y)) ∧ _ at h
    change _ ∧ _ ∧ _ = Real.log (∫ y, k x ((f, brownianFutureGreen z 0), y)) at h
    have hg := And.intro h.1 h.2.1
    simp only [read, ite_eq_left hg, coordinates, h.2.2]
  have hr : r (p, brownianFutureGreen z 0) = e q :=
    Prod.ext (funext (hread p.1)) (funext (hread p.2))
  change R (r _) = Sum.inl q
  rw [hr]
  exact he'.injective.extend_apply Sum.inl _ q


/-- The spatially centered pair in S, `eq:pidef`, read on 𝒳₀(θ). -/
def pinPair (θ : Ioi (0 : ℝ)) (x : ℝ) (p : X θ) : X0 θ :=
  ⟨spatialCenterPair x p.1, spatialCenter_X0 θ x p.1 p.2⟩

/-- Centering in S, `eq:pidef`, is jointly measurable in its center and pair. -/
theorem measurable_pinPair (θ : Ioi (0 : ℝ)) :
    Measurable (fun a : ℝ × X θ => pinPair θ a.1 a.2) := by
  apply (X0_toHeightPair_embedding θ).measurable_comp_iff.mp
  have mp : Measurable (fun a : ℝ × X θ => a.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  exact (spatialCenter_pinned_continuous.measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp mp))).prodMk
    (spatialCenter_pinned_continuous.measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp mp)))

/-- The crossing coordinate in S, `eq:bfdef`, is Borel on the shock domain. -/
theorem measurable_shockZero (θ : Ioi (0 : ℝ)) :
    Measurable (fun p : X θ => shockZero θ p.1 p.2) := by
  let : PolishSpace HeightProfile := ckpz_topology_polish.2
  exact (shockZero_continuous θ).measurable

/-- Shock centering in S, `eq:piShdef`, is measurable on the shock domain. -/
theorem measurable_pinShock (θ : Ioi (0 : ℝ)) :
    Measurable (fun p : X θ => pinPair θ (shockZero θ p.1 p.2) p) :=
  (measurable_pinPair θ).comp ((measurable_shockZero θ).prodMk measurable_id)
/-- The pinned representation in S, `lem:idempotence`, agrees with direct centering. -/
theorem representsShockCenter_eq (θ : Ioi (0 : ℝ)) (p : X θ)
    (q : HeightState × HeightState) (hq : representsShockCenter θ p.1 q) :
    q = X0.toHeightPair (pinPair θ (shockZero θ p.1 p.2) p) := by
  obtain ⟨_, he⟩ := hq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

/-- In S, `thm:nuhat`, pinning by `eq:pidef` makes the offset ζ minus the gap at
zero. The common height cancels by `lem:shift_Sh`. -/
theorem pinShock_offset (θ : Ioi (0 : ℝ)) (p : X θ) (ζ : ℝ)
    (hq : (p.1.1, addHeightConstant p.1.2 (-ζ)) ∈ X θ) :
    pinPair θ (shockZero θ _ hq) ⟨_, hq⟩ =
      shockCenterAtGap θ (pinPair θ 0 p) (ζ - (p.1.2.1 0 - p.1.1.1 0)) := by
  let p₀ := pinPair θ 0 p
  let η := ζ - (p.1.2.1 0 - p.1.1.1 0)
  let q₀ := (p₀.1.1, addHeightConstant p₀.1.2 (-η))
  -- The gap-level center is the shock center of the pinned pair with its offset.
  obtain ⟨hq₀, _, _, hCenter⟩ := shockCenterAtGap_spec θ p₀ η
  change q₀ ∈ X θ at hq₀
  let c := p.1.1.1 0
  -- Adding back the lower height at zero recovers the original offset pair.
  have hOffset : (addHeightConstant q₀.1 c, addHeightConstant q₀.2 c) =
      (p.1.1, addHeightConstant p.1.2 (-ζ)) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext x
      change p.1.1.1 (0 + x) - c + c = p.1.1.1 x
      rw [zero_add, sub_add_cancel]
    · funext x
      change p.1.2.1 (0 + x) - p.1.2.1 0 + -η + c = p.1.2.1 x + -ζ
      rw [zero_add]
      dsimp [η, c]
      ring
  -- The common height leaves the shock center unchanged.
  have hShift := PathLaws.KS.shockCenter_add_constant θ q₀ hq₀ c
  dsimp only at hShift
  rw [hOffset] at hShift
  obtain ⟨_, hShift⟩ := hShift
  apply Subtype.ext
  change shockCenter θ _ hq = (shockCenterAtGap θ p₀ η).1
  exact hShift.symm.trans hCenter.symm

private theorem bounded_intervalIntegrable {g : ℝ → ℝ} (mg : Measurable g)
    (C : ℝ) (hg : ∀ x, ‖g x‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr
    (volume.integrableOn_of_bounded (by simp) mg.aestronglyMeasurable
      (Eventually.of_forall hg))

/-- Fubini interchanges the finite gap average and probability expectation in
S, `thm:nuhat`, for a bounded jointly measurable test. -/
private theorem average_integral_swap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : ℝ × α → ℝ)
    (mg : Measurable g) (C : ℝ) (hC : ∀ p, ‖g p‖ ≤ C)
    (L : ℝ) (hL : 0 < L) :
    Integrable (fun a => ⨍ z in 0..L, g (z, a)) μ ∧
    (⨍ z in 0..L, ∫ a, g (z, a) ∂μ) = ∫ a, (⨍ z in 0..L, g (z, a)) ∂μ := by
  let ν := volume.restrict (Ioc 0 L)
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hi : Integrable g (ν.prod μ) :=
    Integrable.of_bound mg.aestronglyMeasurable C (Eventually.of_forall hC)
  simp only [interval_average_eq_div, sub_zero, intervalIntegral.integral_of_le hL.le]
  refine ⟨hi.integral_prod_right.div_const L, ?_⟩
  rw [integral_div, integral_integral_swap (f := fun z a => g (z, a)) hi]

/-- Translating the averaging interval in S, `thm:nuhat` (KS-E17), has vanishing
expected error for a bounded Borel test and a measurable random displacement. -/
theorem tendsto_window_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : ℝ × α → ℝ) (d : α → ℝ)
    (mg : Measurable g) (md : Measurable d) (C : ℝ) (hC : ∀ p, ‖g p‖ ≤ C) :
    Tendsto (fun L : ℝ => (⨍ z in 0..L, ∫ a, g (z - d a, a) ∂μ) -
      (⨍ z in 0..L, ∫ a, g (z, a) ∂μ)) atTop (𝓝 0) := by
  let shifted (p : ℝ × α) := g (p.1 - d p.2, p.2)
  have ms : Measurable shifted :=
    mg.comp ((measurable_fst.sub (md.comp measurable_snd)).prodMk measurable_snd)
  have hs := fun L hL => average_integral_swap μ shifted ms C (fun _ => hC _) L hL
  have hg := fun L hL => average_integral_swap μ g mg C hC L hL
  let err (L : ℝ) (a : α) :=
    (⨍ z in 0..L, shifted (z, a)) - (⨍ z in 0..L, g (z, a))
  have hd (L : ℝ) (hL : 0 < L) :
      (⨍ z in 0..L, ∫ a, shifted (z, a) ∂μ) -
        (⨍ z in 0..L, ∫ a, g (z, a) ∂μ) = ∫ a, err L a ∂μ := by
    obtain ⟨hi, he⟩ := hs L hL
    obtain ⟨hi', he'⟩ := hg L hL
    rw [he, he', ← integral_sub hi hi']
  have avg_bound (f : ℝ → ℝ) (hf : ∀ x, ‖f x‖ ≤ C) (L : ℝ) (hL : 0 < L) :
      ‖⨍ z in 0..L, f z‖ ≤ C := by
    rw [interval_average_eq_div, sub_zero, norm_div, Real.norm_of_nonneg hL.le,
      div_le_iff₀ hL]
    simpa only [sub_zero, abs_of_nonneg hL.le] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (fun x _ => hf x))
  have hlim (a : α) : Tendsto (fun L => err L a) atTop (𝓝 0) := by
    let f (z : ℝ) := g (z, a)
    have mf : Measurable f := mg.comp (measurable_id.prodMk measurable_const)
    have hi := bounded_intervalIntegrable mf C (fun x => hC (x, a))
    have hb (L : ℝ) (hL : 0 < L) : ‖err L a‖ ≤ (2 * C * |d a|) / L := by
      -- Translate the interval and cancel its common portion by additivity.
      have he : err L a =
          ((∫ z in -d a..0, f z) - ∫ z in (L - d a)..L, f z) / L := by
        dsimp [err, shifted]
        simp only [interval_average_eq_div, sub_zero, ← sub_div]
        change ((∫ z in 0..L, f (z - d a)) - ∫ z in 0..L, f z) / L = _
        rw [intervalIntegral.integral_comp_sub_right, zero_sub,
          intervalIntegral.integral_interval_sub_interval_comm
            (hi _ _) (hi _ _) (hi _ _)]
      rw [he, norm_div, Real.norm_of_nonneg hL.le, div_le_div_iff_of_pos_right hL]
      calc
        _ ≤ ‖∫ z in -d a..0, f z‖ + ‖∫ z in (L - d a)..L, f z‖ := norm_sub_le _ _
        _ ≤ C * |0 - -d a| + C * |L - (L - d a)| :=
          add_le_add (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hC (x, a)))
            (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hC (x, a)))
        _ = _ := by rw [zero_sub, neg_neg, sub_sub_cancel]; ring
    apply squeeze_zero_norm' (eventually_gt_atTop 0 |>.mono fun L hL => hb L hL)
    change Tendsto (fun L : ℝ => (2 * C * |d a|) / L) atTop (𝓝 0)
    simpa only [mul_zero, div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ) :
        Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have hconv : Tendsto (fun L => ∫ a, err L a ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := err)
        (f := fun _ => 0) (fun _ => 2 * C)
        ((eventually_gt_atTop 0).mono fun L hL =>
          ((hs L hL).1.sub (hg L hL).1).aestronglyMeasurable)
        ((eventually_gt_atTop 0).mono fun L hL => Eventually.of_forall fun a =>
          (norm_sub_le _ _).trans (by
            rw [two_mul]
            exact add_le_add (avg_bound _ (fun z => hC (z - d a, a)) L hL)
              (avg_bound _ (fun z => hC (z, a)) L hL)))
        (integrable_const _) (Eventually.of_forall hlim))
  exact hconv.congr' ((eventually_gt_atTop 0).mono fun L hL => (hd L hL).symm)


/-- The offset pair in S, `lem:idempotence`, stays in the ordered two-slope domain. -/
theorem offset_mem_X (θ : Ioi (0 : ℝ)) (p : X θ) (ζ : ℝ) :
    (p.1.1, addHeightConstant p.1.2 (-ζ)) ∈ X θ := by
  obtain ⟨⟨hmTop, hmBot, hpTop, hpBot⟩, hmono⟩ := p.2
  refine ⟨⟨hmTop, hmBot, ?_, ?_⟩, ?_⟩
  · simpa only [addHeightConstant, add_div, add_zero, id_eq] using
      hpTop.add (tendsto_id.const_div_atTop (-ζ))
  · simpa only [addHeightConstant, add_div, add_zero, id_eq] using
      hpBot.add (tendsto_id.const_div_atBot (-ζ))
  · intro x y hxy
    have h := hmono hxy
    change p.1.2.1 x + -ζ - p.1.1.1 x < p.1.2.1 y + -ζ - p.1.1.1 y
    linarith only [h]

/-- For S, `eq:hplusishminus`, the chosen zero is the unique equality of heights. -/
theorem crossing_shockZero (θ : Ioi (0 : ℝ)) (p : X θ) :
    isShockCrossing p.1.1 p.1.2 (shockZero θ p.1 p.2) := by
  intro x
  constructor
  · intro hx
    exact (shockZero_spec θ p.1 p.2).2 x (sub_eq_zero.mpr hx.symm)
  · rintro rfl
    exact (sub_eq_zero.mp (shockZero_spec θ p.1 p.2).1).symm

private theorem measurable_height_iff {A : Type*} [MeasurableSpace A] (f : A → HeightProfile) :
    Measurable f ↔ ∀ q : ℚ, Measurable (fun a => (f a).1 q) := by
  let : PolishSpace HeightProfile := ckpz_topology_polish.2
  let e (u : HeightProfile) (q : ℚ) := u.1 (q : ℝ)
  have he : MeasurableEmbedding e := by
    apply Continuous.measurableEmbedding
    · exact continuous_pi fun _ => continuous_heightPath.eval continuous_const
    · intro u v huv
      apply Subtype.ext
      funext x
      exact Rat.denseRange_cast.induction_on x (isClosed_eq u.2.1 v.2.1) (congrFun huv)
  rw [← he.measurable_comp_iff, measurable_pi_iff]
  rfl

/-- A fixed vertical offset of the input in S, `lem:idempotence`, is measurable. -/
theorem measurable_addHeightConstant (ζ : ℝ) :
    Measurable (fun f : HeightProfile => addHeightConstant f ζ) := by
  apply (measurable_height_iff _).mpr
  intro q
  exact (continuous_heightPath.eval (continuous_const (y := (q : ℝ)))).measurable.add_const ζ

/-- The log-sum triple map in S, Theorem 1.8(ii) with KS-E5, is measurable. -/
theorem measurable_shockTriple : Measurable shockTriple := by
  refine measurable_fst.prodMk (measurable_snd.prodMk (Measurable.subtype_mk ?_))
  apply (measurable_height_iff _).mpr
  intro q
  have he := (continuous_heightPath.eval (continuous_const (y := (q : ℝ)))).measurable
  exact ((measurable_const.mul (he.comp (measurable_subtype_coe.comp
    measurable_fst)).exp).add (measurable_const.mul (he.comp (measurable_subtype_coe.comp
      measurable_snd)).exp)).log

/-- The gap at the origin used to translate the window in S, `thm:nuhat`, is measurable. -/
theorem measurable_originGap (θ : Ioi (0 : ℝ)) :
    Measurable (fun p : X θ => p.1.2.1 0 - p.1.1.1 0) := by
  have he := (continuous_heightPath.eval (continuous_const (y := (0 : ℝ)))).measurable
  exact (he.comp (measurable_snd.comp measurable_subtype_coe)).sub
    (he.comp (measurable_fst.comp measurable_subtype_coe))

/-- The log-sum in S, `eq:Vdef`, commutes with recentering at a crossing,
as used in the triple law of Theorem 1.8(ii), KS-E5. -/
theorem shockTriple_center (f g : HeightProfile) (b : ℝ) (hb : f.1 b = g.1 b) :
    shockTriple (spatialCenterPinned b f, spatialCenterPinned b g) =
      (spatialCenterPinned b f, spatialCenterPinned b g, spatialCenterPinned b (mixingV f g)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Real.log (1 / 2 * Real.exp (f.1 (b + x) - f.1 b) +
      (1 - 1 / 2) * Real.exp (g.1 (b + x) - g.1 b)) =
    Real.log (1 / 2 * Real.exp (f.1 (b + x)) + (1 - 1 / 2) * Real.exp (g.1 (b + x))) -
      Real.log (1 / 2 * Real.exp (f.1 b) + (1 - 1 / 2) * Real.exp (g.1 b))
  rw [← hb, Real.exp_sub, Real.exp_sub]
  have hs : 1 / 2 * Real.exp (f.1 b) + (1 - 1 / 2) * Real.exp (f.1 b) = Real.exp (f.1 b) := by
    ring
  rw [hs, ← Real.log_div (by positivity) (Real.exp_ne_zero _)]
  congr 1
  ring

end PathLaws.KS.TiltedShockLawLocal

end
