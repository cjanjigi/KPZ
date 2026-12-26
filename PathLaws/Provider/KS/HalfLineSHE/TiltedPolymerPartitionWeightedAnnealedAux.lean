module

public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import GreensCDRP.Noise.SpaceTimeNoise
import GreensCDRP.KM.GreenHeatReplacementAux2
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Frozen.Bridge.IsP2PPolymerBrownianBridgeLawZeroInverseTemperature
import PathLaws.Frozen.BI.P10aBridgeDisintegration.ContinuousBrownianBridgePathJoint
import PathLaws.Frozen.Brownian.BrownianBridgeLawEndpointsAe
import Mathlib.Probability.Independence.Integration
import PathLaws.BrownianBridgeGibbs.Update

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Joint measurability of a Green factor in the density of S, `eq:Qdef`. -/
theorem measurable_physicalGreen_comp {A : Type*} [MeasurableSpace A]
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z) {s t : ℝ} (hst : s < t)
    (y x : A → ℝ) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun a => physicalGreen (Z a) t (x a) s (y a) hst) := by
  have hpoint : Measurable (fun a => ((⟨(s, y a, t, x a), hst.le⟩ :
      ↥timeOrderedQuadruples), (1 : ℝ))) :=
    ((measurable_const.prodMk (hy.prodMk (measurable_const.prodMk hx))).subtype_mk).prodMk
      measurable_const
  exact (HeatKernel.continuous_heat_space _).measurable.comp (hx.sub hy) |>.mul
    ((measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_id.prodMk hpoint))

/-- The free tilted starting weight in KS-E42 has finite integral by the Gaussian
exponential moment. -/
theorem integrable_tilted_heat (θ t x : ℝ) (ht : 0 < t) :
    Integrable (fun y => Real.exp (θ * y) * heat t (x - y)) := by
  have hi := (integrable_gaussian_heat_iff ht x (fun y => Real.exp (θ * y))).mp
    (integrable_exp_mul_gaussianReal θ)
  simpa only [heat_sub_comm t x, mul_comm] using hi

/-- The mean of a Green factor in S, `eq:Qdef`, is the free heat kernel, by
`GreensCDRP.isRnField_integrable_and_integral_eq_one`. -/
theorem lintegral_physicalGreen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (s y t x : ℝ) (hst : s < t) :
    (∫⁻ ω, ENNReal.ofReal (physicalGreen (Z ω) t x s y hst) ∂P) =
      ENNReal.ofReal (heat (t - s) (x - y)) := by
  obtain ⟨hi, he⟩ := isRnField_integrable_and_integral_eq_one P W hW Z hZ s y t x 1 hst
  have hpos := (isRnField_ae_positive Ω P W hW Z hZ).mono
    (fun ω h => (h s y t x 1 hst.le).le)
  simp only [physicalGreen, greenFunction, normalizedGreen]
  simp_rw [ENNReal.ofReal_mul (HeatKernel.heat_nonneg _ _)]
  rw [lintegral_const_mul _ (by exact ((ContinuousMap.measurable_eval _).comp hZ.1).ennreal_ofReal),
    ← ofReal_integral_eq_lintegral_ofReal hi hpos, he, ENNReal.ofReal_one, mul_one]

/-- A conull environment subtype carries the original expectations in KS-E42. -/
theorem lintegral_conull_subtype {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) (hEae : ∀ᵐ ω ∂P, ω ∈ E) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω : E, f ω ∂(P.comap (Subtype.val : E → Ω))) = ∫⁻ ω, f ω ∂P := by
  rw [← (MeasurableEmbedding.subtype_coe hE).lintegral_map,
    map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem hEae]

/-- The independent-slab factorization of KS-E42 for S, `eq:Qdef`. -/
theorem lintegral_tiltedPinnedWeight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ x : ℝ) {n : ℕ} (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (q : Fin (n + 1) → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (tiltedPinnedWeight (Z ω) θ x τ hτ q) ∂P) =
      ENNReal.ofReal (tiltedPinnedWeight 1 θ x τ hτ q) := by
  classical
  let p : Fin (n + 2) → ℝ := Fin.snoc q x
  let K (i : Fin (n + 1)) (ω : Ω) := ENNReal.ofReal
    (physicalGreen (Z ω) (τ i.succ) (p i.succ) (τ i.castSucc) (p i.castSucc)
      (hτ Fin.castSucc_lt_succ))
  let H (i : Fin (n + 1)) :=
    ENNReal.ofReal (heat (τ i.succ - τ i.castSucc) (p i.succ - p i.castSucc))
  have hband (i : Fin (n + 1)) :
      Measurable[noiseSigma P W (τ i.castSucc : EReal) (τ i.succ : EReal)
        (EReal.coe_lt_coe_iff.mpr (hτ Fin.castSucc_lt_succ))] (K i) := by
    unfold K physicalGreen greenFunction
    exact (measurable_const.mul
      (measurable_noiseSigma_rnField_apply P W Z hZ _ _ _ _ 1
        (hτ Fin.castSucc_lt_succ))).ennreal_ofReal
  have hm (i : Fin (n + 1)) : Measurable (K i) :=
    (hband i).mono (noiseSigma_le P W hW.1 _ _ _) le_rfl
  have hmean (i : Fin (n + 1)) : (∫⁻ ω, K i ω ∂P) = H i :=
    lintegral_physicalGreen P W hW Z hZ _ _ _ _ _
  -- Separate the last factor of a finite subproduct from the earlier noise.
  have hprod (S : Finset (Fin (n + 1))) :
      (∫⁻ ω, ∏ i ∈ S, K i ω ∂P) = ∏ i ∈ S, H i := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert j S hj ih =>
      have hjnot : j ∉ S := fun hjS => (lt_irrefl j (hj j hjS))
      let a := τ j.castSucc
      let L := fun ω => ∏ i ∈ S, K i ω
      have hL : Measurable[noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)] L := by
        apply Finset.measurable_prod
        intro i hi
        exact (hband i).mono (noiseSigma_mono P W _ _ bot_le
          (EReal.coe_le_coe_iff.mpr (hτ.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt (hj i hi))))) le_rfl
      have hK : Measurable[noiseSigma P W (a : EReal) ⊤ (EReal.coe_lt_top a)] (K j) :=
        (hband j).mono (noiseSigma_mono P W _ _ le_rfl le_top) le_rfl
      have hind : L ⟂ᵢ[P] K j := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le
          (indep_noiseSigma_noiseSigma_top P W hW ⊥ a (EReal.bot_lt_coe a))
          hL.comap_le hK.comap_le
      simp only [Finset.prod_insert hjnot]
      simp_rw [mul_comm (K j _)]
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (S.measurable_prod (fun i _ => hm i)).aemeasurable (hm j).aemeasurable hind,
        ih, hmean, mul_comm]
  -- On the positive Green event the positive-part map commutes with the product.
  have hpositive := isRnField_ae_positive Ω P W hW Z hZ
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * p 0)) * ∏ i, K i ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hpositive] with ω hω
      have hnn (i : Fin (n + 1)) :
          0 ≤ physicalGreen (Z ω) (τ i.succ) (p i.succ) (τ i.castSucc) (p i.castSucc)
            (hτ Fin.castSucc_lt_succ) :=
        mul_nonneg (HeatKernel.heat_nonneg _ _) (hω _ _ _ _ _ _).le
      unfold tiltedPinnedWeight tiltedGreenWeight
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg]
      exact fun i _ => hnn i
    _ = ENNReal.ofReal (Real.exp (θ * p 0)) * ∏ i, H i := by
      rw [lintegral_const_mul _ (Finset.measurable_prod _ (fun i _ => hm i)), hprod]
    _ = _ := by
      unfold tiltedPinnedWeight tiltedGreenWeight physicalGreen greenFunction normalizedGreen
      simp only [ContinuousMap.one_apply, mul_one]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg]
      exact fun _ _ => HeatKernel.heat_nonneg _ _

/-- The pinned numerator of S, `eq:Qdef`, is jointly measurable in the
Green realization and the retained coordinates. -/
theorem measurable_tiltedPinnedWeight_comp {A : Type*} [MeasurableSpace A]
    {n : ℕ} (Z : A → NormalizedGreenFunction) (hZ : Measurable Z)
    (θ x : ℝ) (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ)
    (q : A → (Fin (n + 1) → ℝ)) (hq : Measurable q) :
    Measurable (fun a => tiltedPinnedWeight (Z a) θ x τ hτ (q a)) := by
  have hpad : Measurable (fun a => (Fin.snoc (q a) x : Fin (n + 2) → ℝ)) :=
    (continuous_id.finSnoc (A := fun _ : Fin (n + 2) => ℝ)
      (continuous_const (y := x))).measurable.comp hq
  unfold tiltedPinnedWeight tiltedGreenWeight
  exact (measurable_const.mul ((measurable_pi_apply 0).comp hpad)).exp.mul
    (Finset.measurable_prod _ fun i _ => measurable_physicalGreen_comp Z hZ _
      _ _ ((measurable_pi_apply i.castSucc).comp hpad) ((measurable_pi_apply i.succ).comp hpad))

/-- The Brownian bridge used in S, `eq:BBrep`, is measurable in the starting point
by the endpoint bridge kernel. -/
theorem measurable_bridgeLaw_toMeasure {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (fun y => (bridgeLaw t x 0 y ht).toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hm := (Kernel.measurable_coe
    (PathLaws.BrownianBridgeGibbs.bridgeKernel ht PathLaws.DL.standardWienerPathLaw) hA).comp
      (measurable_id.prodMk (measurable_const (a := x)))
  change Measurable (fun y : ℝ =>
    PathLaws.BrownianBridgeGibbs.bridgeKernel ht PathLaws.DL.standardWienerPathLaw (y, x) A) at hm
  simpa only [PathLaws.BrownianBridgeGibbs.bridgeKernel_apply] using hm

private theorem lintegral_fin_cons {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ q, f q) = ∫⁻ y : ℝ, ∫⁻ u : Fin n → ℝ, f (Fin.cons y u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have heq (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f]
  change (∫⁻ p, (f ∘ e.symm) p) = _
  rw [Measure.volume_eq_prod, lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable]
  simp only [Function.comp_apply]
  simp_rw [heq]

/-- The heat-weighted bridge cylinder of KS-E42, with its starting point
included in the observations as in KS-E38. The interior density comes from
`GreensCDRP.isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature`. -/
theorem lintegral_bridgeLaw_prefix {t : ℝ} (ht : 0 < t) (θ x : ℝ)
    {n : ℕ} (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ)
    (hzero : (τ 0).1 = 0) (htop : (τ (Fin.last (n + 1))).1 = t)
    {B : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y) * heat t (x - y)) *
      (bridgeLaw t x 0 y ht).toMeasure
        ((pathGrid (fun i : Fin (n + 1) => τ i.castSucc)) ⁻¹' B)) =
      ∫⁻ q in B, ENNReal.ofReal (tiltedPinnedWeight 1 θ x
        (fun i => (τ i).1) ((Subtype.strictMono_coe _).comp hτ) q) := by
  let times := fun i => (τ i).1
  have htimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
  let V := tiltedPinnedWeight 1 θ x times htimes
  have hmV : Measurable V :=
    measurable_tiltedPinnedWeight_comp (fun _ => 1) measurable_const θ x times htimes _ measurable_id
  let obs := pathGrid (fun i : Fin (n + 1) => τ i.castSucc)
  have hprefix : Measurable obs := .of_eval fun _ => ContinuousMap.measurable_eval _
  let interior := pathGrid (fun i : Fin n => τ i.succ.castSucc)
  have hinterior : Measurable interior := .of_eval fun _ => ContinuousMap.measurable_eval _
  let prepend (y : ℝ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons y u
  have hcons (y : ℝ) : Measurable (prepend y) :=
    (continuous_const.finCons (A := fun _ : Fin (n + 1) => ℝ)
      (f := fun _ : Fin n → ℝ => y) continuous_id).measurable
  -- Condition on the starting point and use the bridge's interior density.
  have hcyl (y : ℝ) :
      ENNReal.ofReal (Real.exp (θ * y) * heat t (x - y)) *
        (bridgeLaw t x 0 y ht).toMeasure (obs ⁻¹' B) =
        ∫⁻ u in (prepend y) ⁻¹' B, ENNReal.ofReal (V (prepend y u)) := by
    let ν := (bridgeLaw t x 0 y ht).toMeasure
    have hpin := PathLaws.brownianBridgeLaw_endpoints_ae PathLaws.DL.standardWienerPathLaw
      PathLaws.DL.standardWienerPathLaw_isBrownian ht y x
    have hmap : ν.map obs = (ν.map interior).map (prepend y) := by
      rw [Measure.map_map (hcons y) hinterior]
      apply Measure.map_congr
      filter_upwards [hpin] with Y hY
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [obs, pathGrid, Function.comp_apply, Fin.castSucc_zero, Fin.cons_zero, prepend] using
          (show Y (τ 0) = y from (Subtype.ext hzero : τ 0 = ⟨0, le_rfl, ht.le⟩) ▸ hY.1)
      · simp only [obs, interior, pathGrid, Function.comp_apply, Fin.cons_succ, prepend]
    obtain ⟨hd, hs, hlaw⟩ := isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature
      PathLaws.DL.standardWienerPathLaw PathLaws.DL.standardWienerPathLaw_isBrownian
      0 y t x ht n τ hτ hzero htop
    change _ * ν (obs ⁻¹' B) = _
    rw [← Measure.map_apply hprefix hB, hmap, Measure.map_apply (hcons y) hB]
    rw [show ν.map interior = _ from hlaw, p2pFiniteDimLaw,
      withDensity_apply _ (hB.preimage (hcons y))]
    let g := heat t (x - y)
    let U (u : Fin n → ℝ) :=
      ∏ i : Fin (n + 1),
        heat (times i.succ - times i.castSucc)
          ((Fin.snoc (prepend y u) x : Fin (n + 2) → ℝ) i.succ -
            (Fin.snoc (prepend y u) x : Fin (n + 2) → ℝ) i.castSucc)
    have hu (u : Fin n → ℝ) : V (prepend y u) = Real.exp (θ * y) * U u := by
      simp only [V, tiltedPinnedWeight, tiltedGreenWeight, physicalGreen, greenFunction,
        normalizedGreen, ContinuousMap.one_apply, mul_one, Fin.snoc_castSucc, U]
      rfl
    have hmU : Measurable U := by
      have he : U = fun u => V (prepend y u) / Real.exp (θ * y) := by
        funext u
        rw [hu, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
      rw [he]
      exact (hmV.comp (hcons y)).div_const _
    have hg : 0 < g := HeatKernel.heat_pos ht _
    simp only [ContinuousMap.one_apply, mul_one, hzero, htop, sub_zero, Fin.cons_snoc_eq_snoc_cons]
    change ENNReal.ofReal (Real.exp (θ * y) * g) *
      (∫⁻ u in (prepend y) ⁻¹' B, ENNReal.ofReal (U u / g)) = _
    rw [← lintegral_const_mul _ (hmU.div_const g).ennreal_ofReal]
    apply lintegral_congr
    intro u
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hg.le), hu]
    congr 1
    rw [mul_assoc, mul_div_cancel₀ _ hg.ne']
  -- Fubini combines the initial and interior coordinates into one Lebesgue integral.
  calc
    _ = ∫⁻ y, ∫⁻ u in (prepend y) ⁻¹' B, ENNReal.ofReal (V (prepend y u)) :=
      lintegral_congr hcyl
    _ = _ := ?_
  rw [← lintegral_indicator hB, lintegral_fin_cons (hmV.ennreal_ofReal.indicator hB)]
  apply lintegral_congr
  intro y
  rw [← lintegral_indicator (hB.preimage (hcons y))]
  rfl

end PathLaws.KS

end
