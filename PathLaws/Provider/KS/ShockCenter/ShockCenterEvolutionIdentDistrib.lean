module

public import PathLaws.Frozen.KS.ShockCenter.IsPhysicalPairFrom
public import PathLaws.Frozen.KS.ShockCenter.RepresentsShockCenter
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreenDomain

import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
import KPZErgodicity.AppendixC.FieldCarriers
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Frozen.KS.GeometryEvolution.XPreservedAe
import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib
import PathLaws.Frozen.KS.ShockCenter.ShockCenterAddConstant
import PathLaws.Frozen.KS.ShockCenter.ShockCenterMemX0
import PathLaws.Frozen.KS.ShockCenter.ShockCenterSpatialTranslate
import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec
import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedContinuous
import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
import PathLaws.Frozen.KS.Spaces.XBorel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory
open scoped Topology

private abbrev HeightPair := HeightProfile × HeightProfile

local instance : PolishSpace HeightProfile := ckpz_topology_polish.2

private theorem heightPath_continuous :
    Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ TopologicalSpace.induced _ _
  rw [ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem height_eval_continuous :
    Continuous (fun p : HeightProfile × ℝ => p.1.1 p.2) :=
  (heightPath_continuous.comp continuous_fst).eval continuous_snd

private theorem heightCoordinates_embedding :
    MeasurableEmbedding (fun f : HeightProfile => fun r : ℚ => (f.1 r : EReal)) := by
  apply Continuous.measurableEmbedding
  · exact continuous_pi fun _ => EReal.continuous_coe_iff.mpr (height_eval_continuous.comp
      (continuous_id.prodMk continuous_const))
  · intro f g heq
    apply Subtype.ext
    funext x
    refine Rat.denseRange_cast.induction_on x (isClosed_eq f.2.1 g.2.1) ?_
    intro r
    exact EReal.coe_injective (congrFun heq r)

private theorem shockZero_continuous_on_X (θ : Set.Ioi (0 : ℝ)) :
    Continuous (fun p : X θ => shockZero θ p.1 p.2) := by
  let d (x : ℝ) (p : X θ) := p.1.2.1 x - p.1.1.1 x
  have hd (x : ℝ) : Continuous (d x) :=
    (height_eval_continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      continuous_const)).sub
      (height_eval_continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        continuous_const))
  -- Bracket the zero using the signs of the strictly increasing difference.
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  have hz (q : X θ) : d (shockZero θ q.1 q.2) q = 0 :=
    (shockZero_spec θ q.1 q.2).1
  constructor
  · intro l hl
    have hneg : d l p < 0 := (p.2.2 hl).trans_eq (hz p)
    filter_upwards [(hd l).continuousAt.eventually (gt_mem_nhds hneg)] with q hq
    exact lt_of_not_ge fun h => hq.not_ge (by
      change 0 ≤ d l q
      exact (hz q).symm.le.trans (q.2.2.monotone h))
  · intro u hu
    have hpos : 0 < d u p := (hz p).symm.trans_lt (p.2.2 hu)
    filter_upwards [(hd u).continuousAt.eventually (lt_mem_nhds hpos)] with q hq
    exact lt_of_not_ge fun h => hq.not_ge (by
      change d u q ≤ 0
      exact (q.2.2.monotone h).trans (hz q).le)

private theorem center_measurable (θ : Set.Ioi (0 : ℝ)) :
    Measurable (fun p : X θ =>
      (spatialCenterPinned (shockZero θ p.1 p.2) p.1.1,
        spatialCenterPinned (shockZero θ p.1 p.2) p.1.2)) := by
  have hb := shockZero_continuous_on_X θ
  exact (spatialCenter_pinned_continuous.comp
    (hb.prodMk (continuous_fst.comp continuous_subtype_val))).measurable.prodMk
    (spatialCenter_pinned_continuous.comp
      (hb.prodMk (continuous_snd.comp continuous_subtype_val))).measurable

local notation "FutureGreen" => C(BrownianFutureGreenDomain 0, ℝ)

local instance : LocallyCompactSpace (BrownianFutureGreenDomain 0) :=
  (show IsClosed {p : ↥strictTimeOrderedQuadruples | 0 ≤ p.1.1} from
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

private def futureShift (a : ℝ) : C(BrownianFutureGreenDomain 0, BrownianFutureGreenDomain 0) :=
  ⟨fun p => ⟨⟨(p.1.1.1, p.1.1.2.1 + a, p.1.1.2.2.1, p.1.1.2.2.2 + a), p.1.2⟩, p.2⟩,
    by fun_prop⟩

/-- Condition on the initial datum in the use of `eq:Z_shift` in `eq:h_shift0`. -/
private theorem joint_future_shift_identDistrib
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (F : Ω → A) (hF : AEMeasurable F P)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P)
    (b : A → ℝ) (hb : Measurable b) :
    IdentDistrib (fun ω => (F ω, brownianFutureGreen (Z ω) 0))
      (fun ω => (F ω, (brownianFutureGreen (Z ω) 0).comp (futureShift (b (F ω))))) P P := by
  let G (ω : Ω) := brownianFutureGreen (Z ω) 0
  let shift (p : A × FutureGreen) : A × FutureGreen := (p.1, p.2.comp (futureShift (b p.1)))
  let restrictFuture (z : ContinuousGreen) : FutureGreen :=
    z.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hrestrict : Measurable restrictFuture :=
    ContinuousMap.measurable_iff_eval.mpr fun p => ContinuousMap.measurable_eval p.1
  -- For every fixed shift the law remains the same after restricting to future start times.
  have hmarg (a : ℝ) : IdentDistrib (fun ω => (G ω).comp (futureShift a)) G P P := by
    have hlaw := (continuousGreen_shift_identDistrib P W hW Z hZ 0 a).comp hrestrict
    convert hlaw using 2
    · ext p
      have hp : p.1.1.1 < p.1.1.2.2.1 := p.1.2
      change greenFunction (Z _) 1 p.1.1.1 (p.1.1.2.1 + a) p.1.1.2.2.1
        (p.1.1.2.2.2 + a) hp = greenFunction (Z _) 1 (p.1.1.1 + 0) (p.1.1.2.1 + a)
          (p.1.1.2.2.1 + 0) (p.1.1.2.2.2 + a) (add_lt_add_of_lt_of_le hp le_rfl)
      simp only [add_zero]
    · rfl
  have hG := (hmarg 0).aemeasurable_snd
  have hshift : Measurable shift := by
    refine measurable_fst.prodMk (ContinuousMap.measurable_iff_eval.mpr fun p => ?_)
    have hp : Continuous (fun a => futureShift a p) := by
      dsimp only [futureShift, ContinuousMap.coe_mk]
      fun_prop
    exact continuous_eval.measurable.comp
      (measurable_snd.prodMk (hp.measurable.comp (hb.comp measurable_fst)))
  have hpair := hF.prodMk hG
  -- Independence supplies the product law. For each initial value, use the fixed-shift
  -- marginal law on the corresponding section of the measurable test set.
  have hind : IndepFun F G P := indepFun_futureGreen_of_futureNoise P W Z hZ 0 F hF_indep
  have hprod := hind.map_prod_eq_prod_map_map hF hG
  refine ⟨hpair, hshift.comp_aemeasurable hpair, ?_⟩
  change Measure.map (fun ω => (F ω, G ω)) P =
    Measure.map (shift ∘ fun ω => (F ω, G ω)) P
  rw [← AEMeasurable.map_map_of_aemeasurable hshift.aemeasurable hpair, hprod]
  ext s hs
  rw [Measure.map_apply hshift hs, Measure.prod_apply hs, Measure.prod_apply (hshift hs)]
  apply lintegral_congr
  intro f
  have hsection : MeasurableSet (Prod.mk f ⁻¹' s) := measurable_prodMk_left hs
  let shiftGreen (g : FutureGreen) := g.comp (futureShift (b f))
  have hm : Measurable shiftGreen :=
    ContinuousMap.measurable_iff_eval.mpr fun p => ContinuousMap.measurable_eval (futureShift (b f) p)
  change Measure.map G P (Prod.mk f ⁻¹' s) =
    Measure.map G P (shiftGreen ⁻¹' (Prod.mk f ⁻¹' s))
  rw [← Measure.map_apply hm hsection,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hG]
  exact congrArg (fun μ => μ (Prod.mk f ⁻¹' s)) (hmarg (b f)).map_eq.symm

private noncomputable def shockKernel (t : ℝ) (ht : 0 < t) (f : HeightProfile) (G : FutureGreen)
    (b x y : ℝ) : ℝ :=
  G ⟨⟨(0, y - b, t, x), ht⟩, le_rfl⟩ * Real.exp (f.1 y)

private theorem shockKernel_measurable (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Measurable (fun p : ((HeightProfile × FutureGreen) × ℝ) × ℝ =>
      shockKernel t ht p.1.1.1 p.1.1.2 p.1.2 x p.2) := by
  let q (z : ℝ) : BrownianFutureGreenDomain 0 := ⟨⟨(0, z, t, x), ht⟩, le_rfl⟩
  have hq : Continuous q := by
    dsimp only [q]
    fun_prop
  have hG : Measurable (fun p : ((HeightProfile × FutureGreen) × ℝ) × ℝ => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hy : Measurable (fun p : ((HeightProfile × FutureGreen) × ℝ) × ℝ => p.2 - p.1.2) :=
    measurable_snd.sub (measurable_snd.comp measurable_fst)
  exact (continuous_eval.measurable.comp (hG.prodMk (hq.measurable.comp hy))).mul
    (height_eval_continuous.measurable.comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).exp

/-- The change of variables in `eq:h_shift0` moves the crossing shift to the source
coordinate of the Green function and leaves one subtracted initial height. -/
private theorem centered_convolution
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (f : HeightProfile) (b t x : ℝ) (ht : 0 < t) :
    let k := shockKernel t ht f (brownianFutureGreen z 0) b x
    Integrable k ∧ 0 < (∫ y, k y) ∧
      (H (spatialCenterHeight b f, ⟨(0, t), ht.le⟩)).1 x =
        Real.log (∫ y, k y) - f.1 b := by
  let k₀ (y : ℝ) := physicalGreen z t x 0 y ht *
    Real.exp ((spatialCenterHeight b f).1 y)
  obtain ⟨hi, hp, hv⟩ := hH.2.1 (spatialCenterHeight b f) 0 t ht x
  change Integrable k₀ at hi
  change 0 < (∫ y, k₀ y) at hp
  change _ = Real.log (∫ y, k₀ y) at hv
  -- Translate the source variable and undo the common exponential factor.
  have hk : shockKernel t ht f (brownianFutureGreen z 0) b x =
      fun y => Real.exp (f.1 b) * k₀ (y - b) := by
    funext y
    change physicalGreen z t x 0 (y - b) ht * Real.exp (f.1 y) =
      Real.exp (f.1 b) * (physicalGreen z t x 0 (y - b) ht *
        Real.exp (f.1 (b + (y - b)) - f.1 b))
    rw [show b + (y - b) = y by ring, Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  have hint : Integrable (fun y => k₀ (y - b)) :=
    (measurePreserving_sub_right (volume : Measure ℝ) b).integrable_comp_of_integrable hi
  dsimp only
  rw [hk, integral_const_mul, integral_sub_right_eq_self (μ := volume) k₀ b]
  refine ⟨hint.const_mul _, mul_pos (Real.exp_pos _) hp, ?_⟩
  rw [hv, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp, add_sub_cancel_left]

/-- In the shifted field in `eq:h_shift0`, the source shifts cancel and the
physical convolution is evaluated at the translated terminal position. -/
private theorem shifted_convolution
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (f : HeightProfile) (b t x : ℝ) (ht : 0 < t) :
    let k := shockKernel t ht f ((brownianFutureGreen z 0).comp (futureShift b)) b x
    Integrable k ∧ 0 < (∫ y, k y) ∧
      (H (f, ⟨(0, t), ht.le⟩)).1 (b + x) = Real.log (∫ y, k y) := by
  have hk : shockKernel t ht f ((brownianFutureGreen z 0).comp (futureShift b)) b x =
      fun y => physicalGreen z t (b + x) 0 y ht * Real.exp (f.1 y) := by
    funext y
    change physicalGreen z t (x + b) 0 (y - b + b) ht * Real.exp (f.1 y) = _
    rw [sub_add_cancel, add_comm x b]
  rw [hk]
  exact hH.2.1 f 0 t ht (b + x)

private noncomputable def convolutionReadout (t : ℝ) (ht : 0 < t) (x : ℝ)
    (p : (HeightProfile × FutureGreen) × ℝ) : EReal := by
  classical
  let k := shockKernel t ht p.1.1 p.1.2 p.2 x
  exact if Integrable k ∧ 0 < (∫ y, k y) then
    (Real.log (∫ y, k y) - p.1.1.1 p.2 : ℝ)
  else ⊤

private theorem convolutionReadout_measurable (t : ℝ) (ht : 0 < t) (x : ℝ) :
    Measurable (convolutionReadout t ht x) := by
  classical
  let k (p : (HeightProfile × FutureGreen) × ℝ) := shockKernel t ht p.1.1 p.1.2 p.2 x
  have hk : StronglyMeasurable (Function.uncurry k) := (shockKernel_measurable t ht x).stronglyMeasurable
  have hi := (hk.integral_prod_right (ν := volume)).measurable
  have hc : Measurable (fun p : (HeightProfile × FutureGreen) × ℝ => p.1.1.1 p.2) :=
    height_eval_continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hcoe : Continuous ((↑) : ℝ → EReal) := EReal.continuous_coe_iff.mpr continuous_id
  exact Measurable.ite
    ((_root_.measurableSet_integrable (μ := volume) hk).inter (measurableSet_lt measurable_const hi))
    (hcoe.measurable.comp (hi.log.sub hc)) measurable_const

private theorem convolutionReadout_eq (t : ℝ) (ht : 0 < t) (x : ℝ)
    (p : (HeightProfile × FutureGreen) × ℝ)
    (hi : Integrable (shockKernel t ht p.1.1 p.1.2 p.2 x))
    (hpos : 0 < (∫ y, shockKernel t ht p.1.1 p.1.2 p.2 x y)) :
    convolutionReadout t ht x p =
      ((Real.log (∫ y, shockKernel t ht p.1.1 p.1.2 p.2 x y) - p.1.1.1 p.2 : ℝ) : EReal) := by
  simp only [convolutionReadout, ite_eq_left (And.intro hi hpos)]

private noncomputable def shiftedPair (θ : Set.Ioi (0 : ℝ)) (p : X θ) (q : HeightPair) :
    HeightPair :=
  let b := shockZero θ p.1 p.2
  let c := p.1.1.1 b
  let translated := spatialTranslatePair b q
  (addHeightConstant translated.1 (-c), addHeightConstant translated.2 (-c))

/-- The two pairs in `eq:h_shift0` have equal height-pair laws before shock centering. -/
private theorem evolution_shift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Set.Ioi (0 : ℝ)) (initial : Ω → X θ) (hinitial : AEMeasurable initial P)
    (hinitial_indep : IndepFun initial (KPZInvariance.futureNoise W 0) P)
    (h hSh : Ω → Set.Ici (0 : ℝ) → HeightPair) (t : ℝ) (ht : 0 < t)
    (hphysical : ∀ᵐ ω ∂P, ∃ H : PhysicalHeightEvolution,
      is_physical_evolution (Z ω) H ∧
      isPhysicalPairFrom H (initial ω).1 (h ω) ∧
      isPhysicalPairFrom H (shockCenter θ (initial ω).1 (initial ω).2) (hSh ω)) :
    let time : Set.Ici (0 : ℝ) := ⟨t, ht.le⟩
    IdentDistrib (fun ω => hSh ω time) (fun ω => shiftedPair θ (initial ω) (h ω time)) P P := by
  let time : Set.Ici (0 : ℝ) := ⟨t, ht.le⟩
  let b (p : X θ) := shockZero θ p.1 p.2
  let shifted (ω : Ω) := shiftedPair θ (initial ω) (h ω time)
  -- The initial heights coincide at the crossing, so both subtractions use one constant.
  have hcross (p : X θ) : p.1.2.1 (b p) = p.1.1.1 (b p) :=
    sub_eq_zero.mp (shockZero_spec θ p.1 p.2).1
  -- Condition on the entire initial pair and shift the common future field in both coordinates.
  let G (ω : Ω) := brownianFutureGreen (Z ω) 0
  let Gshift (ω : Ω) := (G ω).comp (futureShift (b (initial ω)))
  have hjoint : IdentDistrib (fun ω => (initial ω, G ω)) (fun ω => (initial ω, Gshift ω)) P P :=
    joint_future_shift_identDistrib P W hW Z hZ initial hinitial hinitial_indep b
      (shockZero_continuous_on_X θ).measurable
  -- Read the two convolutions at rational positions, using real values on the
  -- integrable positive locus and the extended-real endpoint elsewhere.
  let read (i : X θ × FutureGreen) :=
    ((fun r : ℚ => convolutionReadout t ht r ((i.1.1.1, i.2), b i.1)),
      (fun r : ℚ => convolutionReadout t ht r ((i.1.1.2, i.2), b i.1)))
  have hread : Measurable read := by
    have hb := (shockZero_continuous_on_X θ).measurable.comp
      (measurable_fst : Measurable (Prod.fst : X θ × FutureGreen → X θ))
    have hp : Measurable (fun i : X θ × FutureGreen => i.1.1) :=
      measurable_subtype_coe.comp measurable_fst
    exact (Measurable.of_eval fun (r : ℚ) => (convolutionReadout_measurable t ht r).comp
      (((measurable_fst.comp hp).prodMk measurable_snd).prodMk hb)).prodMk
      (Measurable.of_eval fun (r : ℚ) => (convolutionReadout_measurable t ht r).comp
        (((measurable_snd.comp hp).prodMk measurable_snd).prodMk hb))
  let coords (p : HeightPair) :=
    ((fun r : ℚ => (p.1.1 r : EReal)), (fun r : ℚ => (p.2.1 r : EReal)))
  have hread_left : (fun ω => coords (hSh ω time)) =ᵐ[P] (fun ω => read (initial ω, G ω)) := by
    filter_upwards [hphysical] with ω hω
    obtain ⟨H, hH, _, hhSh⟩ := hω
    rw [hhSh time]
    apply Prod.ext
    · funext r
      obtain ⟨hi, hpos, hv⟩ :=
        centered_convolution (Z ω) H hH (initial ω).1.1 (b (initial ω)) t r ht
      change ((↑) : ℝ → EReal) _ = convolutionReadout t ht r (((initial ω).1.1, G ω), b (initial ω))
      exact (congrArg ((↑) : ℝ → EReal) hv).trans
        (convolutionReadout_eq t ht r (((initial ω).1.1, G ω), b (initial ω)) hi hpos).symm
    · funext r
      obtain ⟨hi, hpos, hv⟩ :=
        centered_convolution (Z ω) H hH (initial ω).1.2 (b (initial ω)) t r ht
      change ((↑) : ℝ → EReal) _ = convolutionReadout t ht r (((initial ω).1.2, G ω), b (initial ω))
      exact (congrArg ((↑) : ℝ → EReal) hv).trans
        (convolutionReadout_eq t ht r (((initial ω).1.2, G ω), b (initial ω)) hi hpos).symm
  have hread_right : (fun ω => coords (shifted ω)) =ᵐ[P] (fun ω => read (initial ω, Gshift ω)) := by
    filter_upwards [hphysical] with ω hω
    obtain ⟨H, hH, hh, _⟩ := hω
    apply Prod.ext
    · funext r
      obtain ⟨hi, hpos, hv⟩ :=
        shifted_convolution (Z ω) H hH (initial ω).1.1 (b (initial ω)) t r ht
      change ((↑) : ℝ → EReal) _ = convolutionReadout t ht r (((initial ω).1.1, Gshift ω), b (initial ω))
      have he : (shifted ω).1.1 r =
          (H ((initial ω).1.1, ⟨(0, t), ht.le⟩)).1 (b (initial ω) + r) -
            (initial ω).1.1.1 (b (initial ω)) := by
        change (h ω time).1.1 (b (initial ω) + r) + -(initial ω).1.1.1 (b (initial ω)) = _
        rw [hh time, ← sub_eq_add_neg]
      exact (congrArg ((↑) : ℝ → EReal) (he.trans (congrArg (· - _) hv))).trans
        (convolutionReadout_eq t ht r (((initial ω).1.1, Gshift ω), b (initial ω)) hi hpos).symm
    · funext r
      obtain ⟨hi, hpos, hv⟩ :=
        shifted_convolution (Z ω) H hH (initial ω).1.2 (b (initial ω)) t r ht
      change ((↑) : ℝ → EReal) _ = convolutionReadout t ht r (((initial ω).1.2, Gshift ω), b (initial ω))
      have he : (shifted ω).2.1 r =
          (H ((initial ω).1.2, ⟨(0, t), ht.le⟩)).1 (b (initial ω) + r) -
            (initial ω).1.2.1 (b (initial ω)) := by
        change (h ω time).2.1 (b (initial ω) + r) + -(initial ω).1.1.1 (b (initial ω)) = _
        rw [hh time, ← sub_eq_add_neg, hcross]
      exact (congrArg ((↑) : ℝ → EReal) (he.trans (congrArg (· - _) hv))).trans
        (convolutionReadout_eq t ht r (((initial ω).1.2, Gshift ω), b (initial ω)) hi hpos).symm
  have hreadLaw := hjoint.comp hread
  have hcoords := ((IdentDistrib.of_ae_eq hreadLaw.aemeasurable_fst hread_left.symm).symm.trans
    hreadLaw).trans (IdentDistrib.of_ae_eq hreadLaw.aemeasurable_snd hread_right.symm)
  -- Rational evaluations give a measurable embedding of the height-pair space.
  have hE := heightCoordinates_embedding.prodMap heightCoordinates_embedding
  have hleft := hE.aemeasurable_comp_iff.mp hcoords.aemeasurable_fst
  have hright := hE.aemeasurable_comp_iff.mp hcoords.aemeasurable_snd
  refine ⟨hleft, hright, hE.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hE.measurable.aemeasurable hleft,
    AEMeasurable.map_map_of_aemeasurable hE.measurable.aemeasurable hright]
  exact hcoords.map_eq

/-- Shock centering before evolution preserves the law of the shock-centered
pair at positive times (Dunlap–Sørensen, Lemma 2.16, `lem:idempotence`).
Change variables as in `eq:h_shift0` and condition on the initial pair for
`eq:Z_shift`. Cancel the shifts by `eq:h_shift1` and Lemma 2.15, `lem:shift_Sh`. -/
theorem shockCenter_evolution_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Set.Ioi (0 : ℝ))
    (F : Ω → ↥ckpz × ↥ckpz) (hF : AEMeasurable F P)
    (hF_mem : ∀ᵐ ω ∂P, F ω ∈ X θ)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P)
    (h hSh : Ω → Set.Ici (0 : ℝ) → ↥ckpz × ↥ckpz)
    (hsol : ∀ᵐ ω ∂P, ∃ H : PhysicalHeightEvolution,
      is_physical_evolution (Z ω) H ∧
      ∀ hf : F ω ∈ X θ,
        isPhysicalPairFrom H (F ω) (h ω) ∧
          isPhysicalPairFrom H (shockCenter θ (F ω) hf) (hSh ω)) :
    ∀ (t : ℝ) (ht : 0 < t),
      let time : Set.Ici (0 : ℝ) := ⟨t, ht.le⟩
      ∃ g gSh : Ω → KPZErgodicity.HeightState × KPZErgodicity.HeightState,
        (∀ᵐ ω ∂P, representsShockCenter θ (h ω time) (g ω) ∧
          representsShockCenter θ (hSh ω time) (gSh ω)) ∧
        IdentDistrib g gSh P P := by
  classical
  intro t ht
  let time : Set.Ici (0 : ℝ) := ⟨t, ht.le⟩
  obtain ⟨ω₀, hω₀⟩ := hF_mem.exists
  let p₀ : X θ := ⟨F ω₀, hω₀⟩
  have hX := MeasurableEmbedding.subtype_coe (X_borel θ)
  -- Work on the shock domain for the initial crossing and the final pinned readout.
  obtain ⟨liftPair, hlift, hlift_eq⟩ := hX.exists_measurable_extend
    (measurable_id : Measurable (id : X θ → X θ)) (fun _ => ⟨p₀⟩)
  let initial := liftPair ∘ F
  let b (p : X θ) := shockZero θ p.1 p.2
  have hinit : ∀ᵐ ω ∂P, (initial ω).1 = F ω := by
    filter_upwards [hF_mem] with ω hω
    exact congrArg Subtype.val (congrFun hlift_eq (⟨F ω, hω⟩ : X θ))
  obtain ⟨finish, hfinish, hfinish_eq⟩ := hX.exists_measurable_extend (center_measurable θ)
    (fun _ => ⟨(spatialCenterPinned (b p₀) p₀.1.1, spatialCenterPinned (b p₀) p₀.1.2)⟩)
  have hfinish_rep (p : HeightPair) (hp : p ∈ X θ) :
      Prod.map Subtype.val Subtype.val (finish p) = shockCenter θ p hp := by
    rw [show finish p = _ from congrFun hfinish_eq (⟨p, hp⟩ : X θ)]
    rfl
  -- Proposition 2.3 applies to both initial pairs on its common full-measure event.
  have hphysical : ∀ᵐ ω ∂P, ∃ H : PhysicalHeightEvolution,
      is_physical_evolution (Z ω) H ∧
      isPhysicalPairFrom H (initial ω).1 (h ω) ∧
      isPhysicalPairFrom H (shockCenter θ (initial ω).1 (initial ω).2) (hSh ω) ∧
      h ω time ∈ X θ ∧ hSh ω time ∈ X θ := by
    filter_upwards [hinit, hsol, GeometryEvolution.X_preserved_ae P W hW Z hZ θ]
      with ω hinitω hsolω hpresω
    obtain ⟨H, hH, hpair⟩ := hsolω
    obtain ⟨hz, hpres⟩ := hpresω
    have hpair' : ∀ hp : (initial ω).1 ∈ X θ,
        isPhysicalPairFrom H (initial ω).1 (h ω) ∧
          isPhysicalPairFrom H (shockCenter θ (initial ω).1 hp) (hSh ω) := by
      rw [hinitω]
      exact hpair
    obtain ⟨hh, hhSh⟩ := hpair' (initial ω).2
    have heq := (physicalEvolution_characterization_of_unique (Z ω) hz).2 H hH
    have hpresH (p : HeightPair) (hp : p ∈ X θ) :
        (H (p.1, ⟨(0, t), ht.le⟩), H (p.2, ⟨(0, t), ht.le⟩)) ∈ X θ := by
      rw [heq]
      exact hpres 0 p hp t ht
    refine ⟨H, hH, hh, hhSh, ?_, ?_⟩
    · rw [hh time]
      exact hpresH _ (initial ω).2
    · rw [hhSh time]
      exact hpresH _ (shockCenter_mem_X0 θ (initial ω).1 (initial ω).2).1
  let translated (ω : Ω) := spatialTranslatePair (b (initial ω)) (h ω time)
  let shifted (ω : Ω) := shiftedPair θ (initial ω) (h ω time)
  -- Cancel the spatial translation by eq:h_shift1 and the common vertical shift by Lemma 2.15.
  have hcancel : ∀ᵐ ω ∂P, finish (shifted ω) = finish (h ω time) := by
    filter_upwards [hphysical] with ω hω
    obtain ⟨_, _, _, _, hp, _⟩ := hω
    have htmem := spatialTranslate_X θ (b (initial ω)) (h ω time) hp
    have htranslate := (shockCenter_spatialTranslate θ (h ω time) hp (b (initial ω))).2
    obtain ⟨hq, hconstant⟩ := shockCenter_add_constant θ (translated ω) htmem
      (-(initial ω).1.1.1 (b (initial ω)))
    have heq : Prod.map Subtype.val Subtype.val (finish (shifted ω)) =
        Prod.map Subtype.val Subtype.val (finish (h ω time)) :=
      (hfinish_rep _ hq).trans (hconstant.symm.trans (htranslate.trans (hfinish_rep _ hp).symm))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
  have hlaw : IdentDistrib (fun ω => hSh ω time) shifted P P :=
    evolution_shift_identDistrib P W hW Z hZ θ initial (hlift.comp_aemeasurable hF)
      (hF_indep.comp hlift measurable_id) h hSh t ht (hphysical.mono fun _ hω => by
        obtain ⟨H, hH, hh, hhSh, _, _⟩ := hω
        exact ⟨H, hH, hh, hhSh⟩)
  have hcenterLaw := hlaw.comp hfinish
  refine ⟨fun ω => finish (h ω time), fun ω => finish (hSh ω time), ?_, ?_⟩
  · filter_upwards [hphysical] with ω hω
    obtain ⟨_, _, _, _, hp, hpSh⟩ := hω
    exact ⟨⟨hp, hfinish_rep _ hp⟩, ⟨hpSh, hfinish_rep _ hpSh⟩⟩
  · exact (hcenterLaw.trans (IdentDistrib.of_ae_eq hcenterLaw.aemeasurable_snd hcancel)).symm

end PathLaws.KS

end
