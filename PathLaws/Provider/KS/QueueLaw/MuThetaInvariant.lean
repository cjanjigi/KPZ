module

public import PathLaws.Frozen.KS.QueueLaw.MuTheta
public import PathLaws.Frozen.KS.QueueLaw.IsPhysicalSolutionAtZero
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.HasLaw
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology

private def heightCoordinates (f : HeightState) : ℚ → ℝ :=
  fun q => f.1.1 (q : ℝ)

private noncomputable def heightDensityHomeomorph : HeightState ≃ₜ AppendixCExtension.State := by
  obtain ⟨_, _, _, _, hleft, hright, hexp, hlog⟩ := exp_log_homeomorphisms_provider
  exact ⟨⟨expHeightState, logDensityState, hleft, hright⟩, hexp, hlog⟩

private theorem measurableEmbedding_heightCoordinates :
    MeasurableEmbedding heightCoordinates := by
  have hexp := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1
  let : PolishSpace AppendixCExtension.State :=
    AppendixCExtension.normalized_profile_polish.1
  let : PolishSpace HeightState := (Homeomorph.isClosedEmbedding heightDensityHomeomorph).polishSpace
  have hc (q : ℚ) : Continuous (fun f : HeightState => (expHeightState f).1.1 (q : ℝ)) :=
    AppendixCExtension.continuous_profile_value_provider.comp
      ((continuous_subtype_val.comp hexp).prodMk continuous_const)
  have he : Continuous heightCoordinates := by
    apply continuous_pi
    intro q
    simpa only [heightCoordinates, expHeightState, expHeightProfile, expCKPZ_apply, Real.log_exp]
      using (hc q).log (fun f => (expHeightState f).1.2.2.1 _ |>.ne')
  apply he.measurableEmbedding
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact Rat.denseRange_cast.induction_on x (isClosed_eq f.1.2.1 g.1.2.1)
    (fun q => congrFun hfg q)

private noncomputable def pinnedBrownian (ρ : ℝ) (b : brownianProfileDomain ρ) : HeightState :=
  logDensityState (AppendixCExtension.normalize
    ⟨fun x => KPZInvariance.initialProfile b.1 ρ x, b.2⟩)

private theorem measurable_pinnedBrownian (ρ : ℝ) : Measurable (pinnedBrownian ρ) :=
  exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable.comp
    (measurable_brownian_normalized_profile ρ)

private theorem pinnedBrownian_apply (ρ : ℝ) (b : brownianProfileDomain ρ) (x : ℝ) :
    (pinnedBrownian ρ b).1.1 x = b.1 x - b.1 0 + ρ * x := by
  change Real.log (Real.exp (b.1 x + ρ * x) / Real.exp (b.1 0 + ρ * 0)) = _
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

private theorem pinnedBrownian_law (ρ : ℝ) :
    Measure.map (pinnedBrownian ρ)
      (Measure.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ))
        (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose) =
      muTheta ρ := by
  unfold muTheta brownianHeightLaw brownianStateLaw
  rw [Measure.map_map exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
    (measurable_brownian_normalized_profile ρ)]
  rfl

open scoped Classical in
private theorem measurable_centeredConvolution (t : ℝ) (ht : 0 < t) :
    Measurable (fun (p : C(BrownianFutureGreenDomain 0, ℝ) × HeightState) (q : ℚ) =>
      let k (x y : ℝ) := p.1 ⟨⟨(0, y, t, x), ht⟩, le_rfl⟩ * Real.exp (p.2.1.1 y)
      if (Integrable (k (q : ℝ)) ∧ 0 < ∫ y, k (q : ℝ) y) ∧
          (Integrable (k 0) ∧ 0 < ∫ y, k 0 y) then
        Real.log (∫ y, k (q : ℝ) y) - Real.log (∫ y, k 0 y)
      else 0) := by
  let : LocallyCompactSpace ↥strictTimeOrderedQuadruples :=
    (show IsOpen strictTimeOrderedQuadruples from isOpen_lt continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain 0) :=
    (show IsClosed {p : ↥strictTimeOrderedQuadruples | 0 ≤ p.1.1} from
      isClosed_le continuous_const
        (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  let : PolishSpace AppendixCExtension.State :=
    AppendixCExtension.normalized_profile_polish.1
  let : PolishSpace HeightState := (Homeomorph.isClosedEmbedding heightDensityHomeomorph).polishSpace
  let k (x : ℝ) (p : C(BrownianFutureGreenDomain 0, ℝ) × HeightState) (y : ℝ) :=
    p.1 ⟨⟨(0, y, t, x), ht⟩, le_rfl⟩ * Real.exp (p.2.1.1 y)
  have hk (x : ℝ) : StronglyMeasurable (Function.uncurry (k x)) := by
    have hg : Continuous
        (fun a : (C(BrownianFutureGreenDomain 0, ℝ) × HeightState) × ℝ =>
          a.1.1 ⟨⟨(0, a.2, t, x), ht⟩, le_rfl⟩) := by
      exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))
    have hf : Continuous
        (fun a : (C(BrownianFutureGreenDomain 0, ℝ) × HeightState) × ℝ =>
          Real.exp (a.1.2.1.1 a.2)) :=
      AppendixCExtension.continuous_profile_value_provider.comp
        (((continuous_subtype_val.comp exp_log_homeomorphisms_provider.2.2.2.2.2.2.1).comp
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    exact (hg.mul hf).measurable.stronglyMeasurable
  have hmass (x : ℝ) := ((hk x).integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hguard (x : ℝ) :=
    (measurableSet_integrable (μ := (volume : Measure ℝ)) (f := k x) (hk x)).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hmass x))
  exact measurable_pi_iff.mpr fun q =>
    Measurable.ite ((hguard (q : ℝ)).inter (hguard 0))
      ((hmass (q : ℝ)).log.sub (hmass 0).log) measurable_const

private theorem pinnedBrownian_convolution_eq (z : NormalizedGreenFunction)
    (ρ t : ℝ) (ht : 0 < t) (b : brownianProfileDomain ρ) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z b.1 ρ 0 u) (x : ℝ) :
    Integrable (fun y => physicalGreen z t x 0 y ht *
      Real.exp ((pinnedBrownian ρ b).1.1 y)) ∧
    0 < (∫ y, physicalGreen z t x 0 y ht * Real.exp ((pinnedBrownian ρ b).1.1 y)) ∧
    (∫ y, physicalGreen z t x 0 y ht * Real.exp ((pinnedBrownian ρ b).1.1 y)) =
      u.1 (⟨t, ht.le⟩, x) * Real.exp (-b.1 0) := by
  have hx := hu.2 t ht x
  have hi : Integrable (fun y => physicalGreen z t x 0 y ht *
      Real.exp (b.1 y + ρ * y)) := by
    simpa only [zero_add, brownianTiltFamily, KPZInvariance.initialProfile,
      ContinuousMap.coe_mk] using hx.2.2.2.1
  have hm : u.1 (⟨t, ht.le⟩, x) =
      ∫ y, physicalGreen z t x 0 y ht * Real.exp (b.1 y + ρ * y) := by
    simpa only [zero_add, brownianTiltFamily, KPZInvariance.initialProfile,
      ContinuousMap.coe_mk] using hx.2.2.2.2.2.2
  -- Pinning the input multiplies the entire integral by the same positive constant.
  have hscale (y : ℝ) : Real.exp ((pinnedBrownian ρ b).1.1 y) =
      Real.exp (b.1 y + ρ * y) * Real.exp (-b.1 0) := by
    rw [pinnedBrownian_apply, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hscale, ← mul_assoc]
  rw [integral_mul_const, ← hm]
  exact ⟨hi.mul_const _, mul_pos (u.2 _) (Real.exp_pos _), rfl⟩

/-- Dunlap–Sørensen, Proposition 2.8 (`prop:mu-invariant`). Noise-independent
Brownian heights with drift retain their law after physical evolution and pinning.
The scalar stationarity input is `finite_start_spatial_brownian_law_provider`. -/
theorem muTheta_invariant_provider (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (F : Ω → HeightState) (h : Ω → Ici (0 : ℝ) → HeightProfile)
    (hh : ∀ᵐ ω ∂P, is_physical_solution_at_zero (Z ω) (F ω).1 (h ω))
    (hF : HasLaw F (muTheta ρ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (0 : EReal) ⊤ (EReal.coe_lt_top 0)) P) :
    ∀ (t : ℝ) (ht : 0 < t),
      HasLaw (fun ω => spatialCenterPinned 0 (h ω ⟨t, ht.le⟩))
        (muTheta ρ) P := by
  intro t ht
  let BM := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose
  have hBM := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure BM := hBM.1
  have hBMreal := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM id).mpr hBM.2
  let D := Measure.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ)) BM
  have hd := measurableSet_brownian_profile_domain ρ
  have hfull := brownian_profile_domain_ae BM hBMreal ρ
  let : IsProbabilityMeasure D :=
    (MeasurableEmbedding.subtype_coe hd).isProbabilityMeasure_comap
      (hfull.mono fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  -- The admissible Brownian paths carry the full Brownian law under inclusion.
  let E : Ω × brownianProfileDomain ρ → BrownianStartSample Ω := Prod.map id Subtype.val
  have hE : MeasurePreserving E (P.prod D) (P.prod BM) := by
    refine ⟨measurable_id.prodMap measurable_subtype_coe, ?_⟩
    rw [show E = Prod.map id Subtype.val from rfl, ← Measure.map_prod_map _ _
      measurable_id measurable_subtype_coe, Measure.map_id]
    dsimp only [D]
    rw [map_comap_subtype_coe hd, Measure.restrict_eq_self_of_ae_mem hfull]
  -- Independence gives exactly the joint input law of the product Brownian construction.
  let G := fun ω => brownianFutureGreen (Z ω) 0
  have hGnoise := measurable_futureGreen_noiseSigma P W Z hZ 0
  have hG : Measurable G := hGnoise.mono (noiseSigma_le P W hW.1 _ _ _) le_rfl
  have hFG : IndepFun G F P :=
    (indep_of_indep_of_le_right hIndep hGnoise.comap_le).symm
  have hpinned : HasLaw (fun p : Ω × brownianProfileDomain ρ => pinnedBrownian ρ p.2)
      (muTheta ρ) (P.prod D) := by
    refine ⟨((measurable_pinnedBrownian ρ).comp measurable_snd).aemeasurable, ?_⟩
    change Measure.map (pinnedBrownian ρ ∘ Prod.snd) (P.prod D) = _
    rw [← Measure.map_map (measurable_pinnedBrownian ρ) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact pinnedBrownian_law ρ
  have hpair : IdentDistrib (fun ω => (G ω, F ω))
      (fun p : Ω × brownianProfileDomain ρ => (G p.1, pinnedBrownian ρ p.2))
      P (P.prod D) := by
    refine ⟨hG.aemeasurable.prodMk hF.aemeasurable,
      (hG.prodMap (measurable_pinnedBrownian ρ)).aemeasurable, ?_⟩
    change Measure.map (fun ω => (G ω, F ω)) P =
      Measure.map (Prod.map G (pinnedBrownian ρ)) (P.prod D)
    rw [hFG.map_prod_eq_prod_map_map hG.aemeasurable hF.aemeasurable, hF.map_eq,
      ← Measure.map_prod_map _ _ hG (measurable_pinnedBrownian ρ), pinnedBrownian_law ρ]
  -- Read the physical convolution at rational endpoints and subtract its height at zero.
  have hread := hpair.comp (measurable_centeredConvolution t ht)
  have hphysical := IdentDistrib.of_ae_eq hread.aemeasurable_fst (g := fun ω =>
      heightCoordinates (spatialCenterPinned 0 (h ω ⟨t, ht.le⟩))) (by
    filter_upwards [hh] with ω hω
    funext q
    simp only [Function.comp_apply, heightCoordinates, spatialCenterPinned, spatialCenterHeight,
      spatialCenter, zero_add, G, brownianFutureGreen, sheGreen, ContinuousMap.coe_mk]
    rw [ite_eq_left ⟨⟨(hω.2 t ht q).1, (hω.2 t ht q).2.1⟩,
      ⟨(hω.2 t ht 0).1, (hω.2 t ht 0).2.1⟩⟩]
    rw [(hω.2 t ht q).2.2, (hω.2 t ht 0).2.2])
  -- Apply scalar Brownian stationarity on the independent noise/path product.
  obtain ⟨V, _, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM.2
  let U := V (0, ρ)
  have hU := hV 0 ρ
  have hstation := finite_start_spatial_brownian_law_provider P W hW Z hZ BM hBM.2 ρ 0 t ht.le U hU
  have hstationRead := hstation.comp (u := fun (v : C(ℝ × ℝ, ℝ)) (q : ℚ) => v (0, (q : ℝ)))
    (measurable_pi_iff.mpr fun q => ContinuousMap.measurable_eval _)
  have hinput : IdentDistrib E id (P.prod D) (P.prod BM) :=
    ⟨hE.aemeasurable, measurable_id.aemeasurable, hE.map_eq.trans Measure.map_id.symm⟩
  have hstationD := (hinput.comp_of_aemeasurable
    (by rw [hE.map_eq]; exact hstationRead.aemeasurable_fst)).trans
    (hstationRead.trans (hinput.comp_of_aemeasurable
      (by rw [hE.map_eq]; exact hstationRead.aemeasurable_snd)).symm)
  -- The normalized Brownian input removes a constant from both logarithms.
  have hproduct := IdentDistrib.of_ae_eq hread.aemeasurable_snd (g := fun p (q : ℚ) =>
      finiteStartSpatialIncrements 0 t ht.le (U (E p)) (0, (q : ℝ))) (by
    filter_upwards [hE.quasiMeasurePreserving.ae hU] with p hp
    funext q
    have hx := pinnedBrownian_convolution_eq (Z p.1) ρ t ht p.2 (U (E p)) hp (q : ℝ)
    have h0 := pinnedBrownian_convolution_eq (Z p.1) ρ t ht p.2 (U (E p)) hp 0
    simp only [Function.comp_apply, G, brownianFutureGreen, sheGreen, ContinuousMap.coe_mk]
    rw [ite_eq_left ⟨⟨hx.1, hx.2.1⟩, ⟨h0.1, h0.2.1⟩⟩, hx.2.2, h0.2.2,
      Real.log_mul ((U (E p)).2 (⟨t, ht.le⟩, q)).ne' (Real.exp_pos _).ne',
      Real.log_mul ((U (E p)).2 (⟨t, ht.le⟩, 0)).ne' (Real.exp_pos _).ne']
    simp only [finiteStartSpatialIncrements, finiteStartIncrements, brownianStartValue,
      ContinuousMap.coe_mk, sub_zero]
    ring)
  have hb := IdentDistrib.of_ae_eq hstationD.aemeasurable_snd (g := fun p =>
      heightCoordinates (pinnedBrownian ρ p.2)) (ae_of_all _ fun p => by
    funext q
    change (E p).2 q - (E p).2 0 + ρ * ((q : ℝ) - 0) =
      (pinnedBrownian ρ p.2).1.1 q
    rw [pinnedBrownian_apply, sub_zero]
    rfl)
  -- Rational evaluations determine the law in the Gaussian-integral height topology.
  have hlaw := hphysical.symm.trans (hread.trans (hproduct.trans (hstationD.trans hb)))
  have he := measurableEmbedding_heightCoordinates
  have hm := he.aemeasurable_comp_iff.mp hlaw.aemeasurable_fst
  refine ⟨hm, he.map_injective ?_⟩
  calc
    _ = Measure.map (fun ω => heightCoordinates (spatialCenterPinned 0 (h ω ⟨t, ht.le⟩))) P :=
      AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm
    _ = Measure.map (fun p => heightCoordinates (pinnedBrownian ρ p.2)) (P.prod D) :=
      hlaw.map_eq
    _ = Measure.map heightCoordinates
        (Measure.map (fun p : Ω × brownianProfileDomain ρ => pinnedBrownian ρ p.2) (P.prod D)) :=
      (AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hpinned.aemeasurable).symm
    _ = _ := congrArg (Measure.map heightCoordinates) hpinned.map_eq

end PathLaws.KS

end
