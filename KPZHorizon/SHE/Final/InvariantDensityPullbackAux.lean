module

public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- At arbitrary temperature, H `thm:SHE_Buse_unique` (KH-E34) uses the
product law of the initial tuple and the full continuous future Green field.
The endpoint measurability is `GreensCDRP.measurable_noiseSigma_rnField_apply`. -/
theorem initial_tuple_future_she_green_product_law
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z) (β : ℝ)
    (G : Ω → α) (hG : Measurable G)
    (hindep : Indep (MeasurableSpace.comap G inferInstance)
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ) :
    let H : Ω → C(KPZErgodicity.BrownianFutureGreenDomain 0, ℝ) := fun ω =>
      (GreensCDRP.sheGreen (Z ω) β).comp ⟨Subtype.val, continuous_subtype_val⟩
    μ.map (fun ω => (G ω, H ω)) = (μ.map G).prod (μ.map H) := by
  let H : Ω → C(KPZErgodicity.BrownianFutureGreenDomain 0, ℝ) := fun ω =>
    (GreensCDRP.sheGreen (Z ω) β).comp ⟨Subtype.val, continuous_subtype_val⟩
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
      isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (KPZErgodicity.BrownianFutureGreenDomain 0) :=
    (show IsClosed {p : ↥GreensCDRP.strictTimeOrderedQuadruples | (0 : ℝ) ≤ p.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  -- Each Green evaluation belongs to the future noise cut.
  have hpt (p : KPZErgodicity.BrownianFutureGreenDomain 0) :
      Measurable[GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)]
        (fun ω => H ω p) := by
    have he := GreensCDRP.measurable_noiseSigma_rnField_apply μ W Z hZ
      p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 β p.1.2
    have hm := he.mono
      (GreensCDRP.noiseSigma_mono μ W _ (EReal.coe_lt_top 0)
        (EReal.coe_le_coe_iff.mpr p.2) le_top) le_rfl
    exact hm.const_mul _
  have hcut : Measurable[GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)] H := by
    let : MeasurableSpace Ω := GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)
    exact ContinuousMap.measurable_iff_eval.mpr hpt
  have hgreen : Measurable H := hcut.mono (GreensCDRP.noiseSigma_le μ W hW.1 _ _ _) le_rfl
  -- Independence of the two coordinates gives the product of their laws.
  have hi : IndepFun G H μ := indep_of_indep_of_le_right hindep hcut.comap_le
  exact hi.map_prod_eq_prod_map_map hG.aemeasurable hgreen.aemeasurable

private theorem measurableSet_eventually_of_closed {A X : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (l : Filter X) [l.IsCountablyGenerated] {p : A → X → Prop}
    (hp : ∀ x, IsClosed {a | p a x}) :
    MeasurableSet {a | ∀ᶠ x in l, p a x} := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  rw [show {a | ∀ᶠ x in l, p a x} = ⋃ n : ℕ, ⋂ x ∈ s n, {a | p a x} by
    ext a
    simp only [Set.mem_ofPred_eq, hs.1.eventually_iff, true_and, Set.mem_iUnion, Set.mem_iInter]]
  exact MeasurableSet.iUnion fun n => (isClosed_iInter fun x =>
    isClosed_iInter fun _ : x ∈ s n => hp x).measurableSet

private theorem measurableSet_static_tendsto {A X : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (l : Filter X) [l.IsCountablyGenerated] (u : A → X → ℝ)
    (hu : ∀ x, Continuous (fun a => u a x)) (c : ℝ) :
    MeasurableSet {a | Tendsto (u a) l (𝓝 c)} := by
  simp only [Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff, true_imp_iff,
    Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_eventually_of_closed l
    (fun x => Metric.isClosed_closedBall.preimage (hu x))

private theorem measurableSet_static_limsup_lt {A X : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (l : Filter X) [l.IsCountablyGenerated] (u : A → X → ℝ)
    (hu : ∀ x, Continuous (fun a => u a x)) (c : ℝ) :
    MeasurableSet {a | limsup (fun x => (u a x : EReal)) l < (c : EReal)} := by
  have h (a : A) : limsup (fun x => (u a x : EReal)) l < (c : EReal) ↔
      ∃ q : ℚ, (q : ℝ) < c ∧ ∀ᶠ x in l, u a x ≤ (q : ℝ) := by
    constructor
    · intro ha
      obtain ⟨b, hb, hbc⟩ := EReal.lt_iff_exists_real_btwn.mp ha
      obtain ⟨q, hbq, hqc⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hbc)
      refine ⟨q, hqc, (eventually_lt_of_limsup_lt hb).mono fun x hx => ?_⟩
      exact ((EReal.coe_lt_coe_iff.mp hx).trans hbq).le
    · rintro ⟨q, hqc, hq⟩
      exact (limsup_le_of_le (by isBoundedDefault)
        (hq.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx)).trans_lt
        (EReal.coe_lt_coe_iff.mpr hqc)
  simp only [h, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    (measurableSet_eventually_of_closed l fun x => isClosed_le (hu x) continuous_const)

private theorem measurableSet_static_limsup_nonpos {A X : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (l : Filter X) [l.IsCountablyGenerated] (u : A → X → ℝ)
    (hu : ∀ x, Continuous (fun a => u a x)) :
    MeasurableSet {a | limsup (fun x => (u a x : EReal)) l ≤ 0} := by
  have h (a : A) : limsup (fun x => (u a x : EReal)) l ≤ 0 ↔
      ∀ q : ℚ, 0 < (q : ℝ) → ∀ᶠ x in l, u a x ≤ (q : ℝ) := by
    constructor
    · intro ha q hq
      exact ((limsup_le_iff').mp ha _ (EReal.coe_pos.mpr hq)).mono
        fun _ hx => EReal.coe_le_coe_iff.mp hx
    · intro ha
      apply (limsup_le_iff').mpr
      intro b hb
      obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
      obtain ⟨q, hq, hqc⟩ := exists_rat_btwn (EReal.coe_pos.mp hc)
      exact (ha q hq).mono fun _ hx =>
        (EReal.coe_le_coe_iff.mpr (hx.trans hqc.le)).trans hcb.le
  rw [show {a | limsup (fun x => (u a x : EReal)) l ≤ 0} =
      ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ)), {a | ∀ᶠ x in l, u a x ≤ (q : ℝ)} by
    ext a
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h a]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ : 0 < (q : ℝ) =>
    measurableSet_eventually_of_closed l fun x => isClosed_le (hu x) continuous_const

private theorem measurableSet_continuous_static_class (lam : ℝ) :
    MeasurableSet {F : C(ℝ, ℝ) | ∃ f ∈ staticInitialDataClass lam,
      ∀ x : ℝ, F x = (f x : ℝ)} := by
  let S := {F : C(ℝ, ℝ) | ∀ x : ℝ, 0 < F x}
  -- Positive paths are detected on a countable compact exhaustion of the line.
  have hS : MeasurableSet S := by
    have heq : S = ⋂ n : ℕ, {F : C(ℝ, ℝ) | Set.MapsTo F
        (Set.Icc (-(n : ℝ)) (n : ℝ)) (Set.Ioi 0)} := by
      ext F
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.MapsTo, Set.mem_Ioi]
      refine ⟨fun h _ x _ => h x, fun h x => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact h n ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hn⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ =>
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).measurableSet
  let f (F : S) (x : ℝ) : AppendixC.PositiveReal := ⟨F.1 x, F.2 x⟩
  have hlog (x : ℝ) : Continuous (fun F : S => Real.log (F.1 x)) :=
    (continuous_eval_const x |>.comp continuous_subtype_val).log
      (fun F => (F.2 x).ne')
  have hlocal (F : S) : locally_bounded_above_log (f F) := by
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image (F.1.continuous.log (fun x => (F.2 x).ne'))).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  let right (F : S) (x : AppendixC.PositiveReal) := Real.log (F.1 x) / (x : ℝ)
  let left (F : S) (x : AppendixC.NegativeReal) := Real.log (F.1 x) / |(x : ℝ)|
  let both (F : S) (x : {x : ℝ // x ≠ 0}) := Real.log (F.1 x) / |(x : ℝ)|
  let : AppendixC.positiveInfinity.IsCountablyGenerated :=
    inferInstanceAs (comap (fun x : AppendixC.PositiveReal => (x : ℝ)) atTop).IsCountablyGenerated
  let : AppendixC.negativeInfinity.IsCountablyGenerated :=
    inferInstanceAs (comap (fun x : AppendixC.NegativeReal => (x : ℝ)) atBot).IsCountablyGenerated
  -- The slope conditions use closed bounds on logarithmic evaluations.
  have h₁ : MeasurableSet {F : S | AppendixC.g1 (f F) lam} := by
    exact (measurableSet_static_limsup_lt AppendixC.negativeInfinity left
      (fun x => (hlog x).div_const _) lam).inter
      (measurableSet_static_tendsto AppendixC.positiveInfinity right
        (fun x => (hlog x).div_const _) lam)
  have h₂ : MeasurableSet {F : S | AppendixC.g2 (f F) lam} := by
    exact (measurableSet_static_tendsto AppendixC.negativeInfinity left
      (fun x => (hlog x).div_const _) |lam|).inter
      (measurableSet_static_limsup_lt AppendixC.positiveInfinity right
        (fun x => (hlog x).div_const _) |lam|)
  have h₃ : MeasurableSet {F : S | AppendixC.g3 (f F)} :=
    measurableSet_static_limsup_nonpos (comap (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|) atTop)
      both (fun x => (hlog x).div_const _)
  have hdata : MeasurableSet {F : S | f F ∈ staticInitialDataClass lam} := by
    have heq : {F : S | f F ∈ staticInitialDataClass lam} = {F : S |
        (0 < lam → AppendixC.g1 (f F) lam) ∧ (lam < 0 → AppendixC.g2 (f F) lam) ∧
        (lam = 0 → AppendixC.g3 (f F))} := by
      ext F
      refine ⟨fun h => h.2.2, fun h => ⟨?_, hlocal F, h⟩⟩
      exact F.1.continuous.measurable.subtype_mk
    rw [heq]
    simp only [Set.ofPred_and]
    convert (MeasurableSet.iInter fun _ : 0 < lam => h₁).inter
      ((MeasurableSet.iInter fun _ : lam < 0 => h₂).inter
        (MeasurableSet.iInter fun _ : lam = 0 => h₃)) using 1
    ext F
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have himage := (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hdata
  convert himage using 1
  ext F
  constructor
  · rintro ⟨g, hg, heq⟩
    let Fpos : S := ⟨F, fun x => heq x ▸ (g x).2⟩
    have hf : f Fpos = g := funext fun x => Subtype.ext (heq x)
    refine ⟨Fpos, ?_, rfl⟩
    change f Fpos ∈ staticInitialDataClass lam
    rwa [hf]
  · rintro ⟨Fpos, hF, rfl⟩
    exact ⟨f Fpos, hF, fun _ => rfl⟩

/-- For H `thm:SHE_Buse_unique` (KH-E34), the independent copy in the
product has the same almost-sure class membership as the initial tuple.
The class is the accepted `staticInitialDataClass`. -/
theorem ae_static_initial_tuple_map {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {μ : Measure Ω} {G : Ω → C(ℝ, Fin k → ℝ)} (hG : Measurable G)
    (lam : Fin k → ℝ)
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      ∃ f ∈ staticInitialDataClass (lam i), ∀ x : ℝ, G ω x i = (f x : ℝ)) :
    ∀ᵐ F ∂μ.map G, ∀ i : Fin k,
      ∃ f ∈ staticInitialDataClass (lam i), ∀ x : ℝ, F x i = (f x : ℝ) := by
  refine (ae_map_iff hG.aemeasurable ?_).mpr hclass
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  let pr : C(ℝ, Fin k → ℝ) → C(ℝ, ℝ) := fun F =>
    ⟨fun x => F x i, (continuous_apply i).comp F.continuous⟩
  have hpr : Measurable pr := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval x)
  exact (measurableSet_continuous_static_class (lam i)).preimage hpr

end KPZHorizon

end
