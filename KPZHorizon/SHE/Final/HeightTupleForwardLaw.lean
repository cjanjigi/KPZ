module

public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightEvolution
public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightPathLaw
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZErgodicity.Frozen.Main.HeightTuple.BusemannHeightTuplePathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticRatio
import KPZHorizon.SHE.NormalizedBoundaryReadout
import KPZHorizon.SHE.BusemannStaticRatioScaling
import KPZHorizon.SHE.BusemannHorizonFiniteLawWired
import KPZHorizon.HorizonExistence
import KPZHorizon.OCY.ScalingReadouts
import KPZHorizon.Provider.SHE.Green.SheGreenUnitTemperatureLaw
import KPZErgodicity.Main.Provider.HeightTuple.BusemannHeightTupleStationaryTotallyErgodic
import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleCutProductLaw
import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
import GreensCDRP.Topology.Provider.CKPZTopologyEq

/-! The joint forward law of the two-sided KPZ height tuple in H
`joint_invar` and `thm:Busedrift` (KH-E2). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology NNReal

namespace KPZHorizon

private theorem measurable_green_field {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z) (β : ℝ) :
    Measurable (fun ω => GreensCDRP.sheGreen (Z ω) β) := by
  let _ : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
      continuous_snd.snd.fst).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact (measurable_she_green_readout Z hZ β).comp
    (f := fun ω : Ω => (q, ω)) (measurable_const.prodMk measurable_id)

private theorem height_forward_finite_readout
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZm : Measurable Z)
    (β : PositiveTemperature) {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2))
    (hS : ∀ F : HeightSlopeState lam, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1)
    (ν : ProbabilityMeasure (HeightSlopeState lam)) (n m : ℕ)
    (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < (t j : ℝ)) (y : Fin m → ℝ) :
    ∀ᵐ p ∂ μ.prod (ν : Measure (HeightSlopeState lam)), ∀ j,
      (fun i l => Real.exp (β.1 * (S p.1 (t j) p.2).1 i (y l))) =
        normalizedSheFiniteEvaluation (k := k) (t j : ℝ) (ht j) y
          (GreensCDRP.sheGreen (Z p.1) β.1,
            PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (p.2.1 i).1)) := by
  apply ae_all_iff.mpr
  intro j
  let den (F : HeightSlopeState lam) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F.1 i).1)
  have hden : Measurable den := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    apply Measurable.of_eval
    intro i
    have h := (ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
        (measurable_subtype_coe : Measurable (Subtype.val : HeightSlopeState lam → _))))
    exact Real.measurable_exp.comp (measurable_const.mul h)
  let A (p : Ω × HeightSlopeState lam) := fun i l =>
    Real.exp (β.1 * (S p.1 (t j) p.2).1 i (y l))
  let D (p : Ω × HeightSlopeState lam) :=
    normalizedSheFiniteEvaluation (k := k) (t j : ℝ) (ht j) y
      (GreensCDRP.sheGreen (Z p.1) β.1, den p.2)
  have hA : Measurable A := Measurable.of_eval fun i => Measurable.of_eval fun l =>
    Real.measurable_exp.comp (measurable_const.mul ((ContinuousMap.measurable_eval (y l)).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp (hSm (t j)))))))
  have hD : Measurable D := (measurable_normalizedSheFiniteEvaluation (k := k) _ (ht j) y).comp
    (((measurable_green_field Z hZm β.1).comp measurable_fst).prodMk (hden.comp measurable_snd))
  have hM : MeasurableSet {p | A p = D p} := measurableSet_eq_fun hA hD
  change A =ᵐ[μ.prod (ν : Measure (HeightSlopeState lam))] D
  apply (Measure.ae_prod_iff_ae_ae hM).2
  apply (Measure.ae_ae_comm hM).2
  refine Eventually.of_forall fun F => (hS F).mono fun ω hω => ?_
  rcases hω (t j) with ⟨hz, _⟩ | ⟨_, V, hV, hVpos, hlog⟩
  · exact ((ht j).ne' (by rw [hz]; rfl)).elim
  · funext i l
    change Real.exp (β.1 * (S ω (t j) F).1 i (y l)) = D (ω, F) i l
    rw [hlog (y l), ← mul_div_assoc, mul_div_cancel_left₀ _ β.2.ne', Real.exp_log (hVpos _ _)]
    exact (normalized_she_boundary_integral_formula (Z ω) β (t j) (ht j) (den F) _ hV).2.2 _ _

private theorem height_reference_finite_readout
    (z : GreensCDRP.NormalizedGreenFunction) (β : PositiveTemperature) {k : ℕ}
    (b : Fin k → ContinuousCocycle)
    (hadd : ∀ (i : Fin k) (p q r : ℝ × ℝ),
      b i (p, q) + b i (q, r) = b i (p, r))
    (hrec : ∀ (i : Fin k) (t y : ℝ) (ht : 0 < t),
      let g := signedRecoveryIntegrand z (b i) 0 0 0 t y ht
      Integrable g ∧ 0 < ∫ w, g w ∧ Real.exp (b i ((0, 0), (t, y))) = ∫ w, g w)
    (t : ℝ) (ht : 0 < t) (i : Fin k) (y : ℝ) :
    let f : ℝ → AppendixC.PositiveReal := fun x =>
      ⟨Real.exp (b i ((0, 0), (0, β.1 ^ 2 * x))), Real.exp_pos _⟩
    is_she_static_ratio (sheUnitTemperatureGreen z β.1 β.2) f 0 ((t, 0), (t, y))
      (Real.exp (b i ((β.1 ^ 4 * t, 0), (β.1 ^ 4 * t, β.1 ^ 2 * y)))) := by
  intro f
  have ht' : 0 < β.1 ^ 4 * t := mul_pos (pow_pos β.2 _) ht
  have hm (x : ℝ) : Integrable (fun w => (f w : ℝ) *
        sheUnitTemperatureGreen z β.1 β.2 ⟨(0, w, t, x), ht⟩) ∧
      0 < (∫ w, (f w : ℝ) * sheUnitTemperatureGreen z β.1 β.2 ⟨(0, w, t, x), ht⟩) ∧
      (∫ w, (f w : ℝ) * sheUnitTemperatureGreen z β.1 β.2 ⟨(0, w, t, x), ht⟩) =
        Real.exp (b i ((0, 0), (β.1 ^ 4 * t, β.1 ^ 2 * x))) := by
    obtain ⟨hI, hpos, heq⟩ := hrec i (β.1 ^ 4 * t) (β.1 ^ 2 * x) ht'
    have hfx (w : ℝ) : (f (w / β.1 ^ 2) : ℝ) = Real.exp (b i ((0, 0), (0, w))) := by
      change Real.exp (b i ((0, 0), (0, β.1 ^ 2 * (w / β.1 ^ 2)))) = _
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ β.2.ne')]
    have hs := she_static_mass_unit_temperature_scale z β.1 β.2 0 t x ht f
    have hfun : (fun w => (f (w / β.1 ^ 2) : ℝ) *
        GreensCDRP.sheGreen z 1 ⟨(β.1 ^ 4 * 0, w, β.1 ^ 4 * t, β.1 ^ 2 * x),
          mul_lt_mul_of_pos_left ht (pow_pos β.2 4)⟩) =
        signedRecoveryIntegrand z (b i) 0 0 0 (β.1 ^ 4 * t) (β.1 ^ 2 * x) ht' := by
      funext w
      rw [hfx]
      simp only [signedRecoveryIntegrand, mul_zero, mul_comm]
    dsimp only at hs
    rw [hfun] at hs
    refine ⟨hs.1.mpr hI, ?_, (hs.2 hI).trans heq.symm⟩
    rwa [hs.2 hI]
  obtain ⟨hIy, hPy, heqY⟩ := hm y
  obtain ⟨hI0, hP0, heq₀⟩ := hm 0
  refine ⟨ht, ht, hIy, hI0, hPy, hP0, ?_⟩
  dsimp only
  rw [heqY, heq₀, mul_zero, ← Real.exp_sub]
  congr 1
  exact eq_sub_of_add_eq' (hadd i (0, 0) (β.1 ^ 4 * t, 0) (β.1 ^ 4 * t, β.1 ^ 2 * y))

set_option linter.unusedVariables false in
/-- The two-sided height tuple for H `joint_invar` and `thm:Busedrift` has the
forward law of the common-noise Cole–Hopf evolution in `KPZeqn), started from
the independent initial tuple as in KH-E1. The rescaling in KH-E2 uses
`exists_scaled_busemann_height_path_factor` from KH-PROVE-FINAL-HEIGHT-TIME-SCALE.
The time-zero law uses `busemann_horizon_finite_height_law` from H
`cor:SHEBuse=KPZH`. The input product law uses
`busemann_tuple_cut_product_law_provider`. -/
theorem exists_kpz_height_forward_path_law_of_deps
    (h_exists_scaled_busemann_height_path_factor :
      ∀
          (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
          (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
          (hW : GreensCDRP.IsWhiteNoise P.1 W)
          (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
            W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
          (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
          (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
          (B : HermiteSobolev.HDual → SignedCocycle)
          (hB : is_original_noise_busemann P.1 W Z B)
          (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ),
          let Q₁ := busemannHeightTuplePathLaw P.1 B (fun i => lam i / β.1)
          ∃ L : (ℝ → HeightTuple k) → (ℝ → HeightSlopeState lam), Measurable L ∧
            (∀ t : ℝ, ∀ᵐ p ∂Q₁, ∀ (x : ℝ) (i : Fin k),
              (L p t).1 i x = (p (β.1 ^ 4 * t) i).1.1 (β.1 ^ 2 * x) / β.1) ∧
            (∀ r : ℝ, ∀ᵐ p ∂Q₁, L (tupleTimeShift (β.1 ^ 4 * r) p) = tupleTimeShift r (L p)) ∧
            IsProbabilityMeasure (Q₁.map L) ∧
            (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) (Q₁.map L) (Q₁.map L)) ∧
            ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (Q₁.map L))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
    (ZΩ : GreensCDRP.NormalizedGreenField Ω)
    (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (k : ℕ) (lam : OrderedDrifts k)
    (S : KpzHeightEvolution Ω lam.1)
    (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2))
    (hS : ∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1)
    (ν : ProbabilityMeasure (HeightSlopeState lam.1))
    (hν : is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν)) :
    ∃ Q : Measure (ℝ → HeightSlopeState lam.1), IsProbabilityMeasure Q ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
      (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) Q) ∧
      Measure.map (fun p : ℝ → HeightSlopeState lam.1 => p 0) Q = ν ∧
      Measure.map (fun p : ℝ → HeightSlopeState lam.1 => fun t : ℝ≥0 => p t) Q =
        kpzHeightPathLaw μ lam.1 S ν (Measurable.of_eval hSm) := by
  -- Rescale the two-sided ergodic path law at the prescribed unit directions.
  obtain ⟨L, hLm, hL, _, hQprob, hQshift, hQerg⟩ :=
    h_exists_scaled_busemann_height_path_factor ι P W hW hrecall Z hZ B hB β k lam.1
  let Q₁ := busemannHeightTuplePathLaw P.1 B (fun i => lam.1 i / β.1)
  let Q := Q₁.map L
  obtain ⟨θ, hθ, _⟩ := kpz_horizon_law_exists_unique_provider β
  have hcut := busemann_tuple_cut_product_law_provider ι P W hW hrecall Z hZ B hB
    k (fun i => lam.1 i / β.1) 0
  have hfinite := height_forward_finite_readout μ ZΩ hZΩ.1 β lam.1 S hSm hS ν
  obtain ⟨E, hEm, hEone, hE⟩ := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  let p₀ : Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) :=
    HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure p₀ := ⟨P.2.1.measure_univ⟩
  have hEm' : @MeasurableSet (NullMeasurableSpace HermiteSobolev.HDual P.1) inferInstance E := hEm
  have hEae : ∀ᵐ ω ∂p₀, ω ∈ E := (mem_ae_iff_prob_eq_one (μ := p₀) hEm').2 hEone
  have hreference : ∀ᵐ ω ∂p₀, ∀ (t : ℝ) (ht : 0 < t) (i : Fin k) (y : ℝ),
      let b := B ω (lam.1 i / β.1) .minus
      let f : ℝ → AppendixC.PositiveReal := fun x =>
        ⟨Real.exp (b ((0, 0), (0, β.1 ^ 2 * x))), Real.exp_pos _⟩
      is_she_static_ratio (sheUnitTemperatureGreen (Z ω) β.1 β.2) f 0 ((t, 0), (t, y))
        (Real.exp (b ((β.1 ^ 4 * t, 0), (β.1 ^ 4 * t, β.1 ^ 2 * y)))) := by
    filter_upwards [hEae] with ω hω
    intro t ht i y
    have h := hE ω hω
    exact height_reference_finite_readout (Z ω) β (fun j => B ω (lam.1 j / β.1) .minus)
      (fun j p q r => h.2.2.1 (lam.1 j / β.1) .minus p.1 p.2 q.1 q.2 r.1 r.2)
      (fun j u v hu => h.2.2.2.2 0 u 0 0 v (lam.1 j / β.1) .minus hu) t ht i y
  -- The accepted finite height readout identifies the full time-zero tuple.
  classical
  let d : Fin k → ℝ := fun i => lam.1 i / β.1
  let M := BusemannTupleSample P.1 B d
  let pM := busemannTupleSampleMeasure P.1 B d
  have hdom := (busemann_height_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB k d).1
  let : p₀.IsComplete := Measure.completion.isComplete P.1
  have hdomm : MeasurableSet {ω : NullMeasurableSpace HermiteSobolev.HDual P.1 |
      B ω ∈ busemannTupleDomain d} := by
    have hn : p₀ {ω | ¬ B ω ∈ busemannTupleDomain d} = 0 := ae_iff.mp hdom
    exact (measurableSet_of_null hn).of_compl
  have hpmap : pM.map (Subtype.val : M → NullMeasurableSpace HermiteSobolev.HDual P.1) = p₀ :=
    (map_comap_subtype_coe hdomm p₀).trans (Measure.restrict_eq_self_of_ae_mem hdom)
  let _ : MeasurableSpace SignedCocycle := signedCocycleSigma
  let D (ω : M) := busemannTupleState d ⟨B ω.1, ω.2⟩
  have hBm : Measurable (fun ω : NullMeasurableSpace HermiteSobolev.HDual P.1 => B ω) := hB.1
  have hD : Measurable D := (busemannTupleState_measurable d).comp
    ((hBm.comp measurable_subtype_coe).subtype_mk)
  let H (p : ℝ → Fin k → AppendixCExtension.State) (t : ℝ) (i : Fin k) :=
    logDensityState (p t i)
  have hH : Measurable H := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable.comp
      ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hQ₁map : Q₁ = pM.map (H ∘ D) := Measure.map_map hH hD
  have hmp : MeasurePreserving (H ∘ D) pM Q₁ := ⟨hH.comp hD, hQ₁map.symm⟩
  have hco : MeasurePreserving (Subtype.val : M → NullMeasurableSpace HermiteSobolev.HDual P.1)
      pM p₀ := ⟨measurable_subtype_coe, hpmap⟩
  have hsign : ∀ᵐ ω ∂p₀, ∀ i : Fin k, d i ∈ equalSignDomain (B ω) :=
    ae_all_iff.mpr fun i =>
      original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB (d i)
  let U (ω : M) := L (H (D ω)) 0
  have hU : Measurable U := (measurable_pi_apply 0).comp (hLm.comp hmp.measurable)
  have hU0 : ∀ᵐ ω ∂pM, ∀ (x : ℝ) (i : Fin k),
      (U ω).1 i x = B ω.1 (d i) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (hL 0), hco.quasiMeasurePreserving.ae hsign]
      with ω hω hs x i
    have he := hω x i
    change (U ω).1 i x = Real.log (Real.exp (B ω.1 (d i) .minus
      ((β.1 ^ 4 * 0, 0), (β.1 ^ 4 * 0, β.1 ^ 2 * x)))) / β.1 at he
    rw [mul_zero, Real.log_exp, hs i] at he
    exact he
  let F : HeightSlopeState lam.1 → C(ℝ, Fin k → ℝ) :=
    fun f => PathLaws.WholeLine.bundleProfiles (fun i => (f.1 i).1)
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun x =>
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  have hFc : (borel C(ℝ, Fin k → ℝ)).comap F = (inferInstance : MeasurableSpace (HeightSlopeState lam.1)) := by
    apply le_antisymm hF.comap_le
    change MeasurableSpace.comap Subtype.val MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    apply measurable_iff_comap_le.mp
    let : MeasurableSpace (HeightSlopeState lam.1) := (borel C(ℝ, Fin k → ℝ)).comap F
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval x).comp (comap_measurable F))
  let J := PathLaws.Cadlag.profileProjection lam.1
  have hJ : Measurable J := PathLaws.Cadlag.measurable_profileProjection_provider _
  obtain ⟨m₀, hm₀, hprojection⟩ := hθ.2 k lam
  have hfiniteν : (ν : Measure (HeightSlopeState lam.1)).map F = (θ : Measure HorizonPath).map J := by
    change _ = (θ : Measure HorizonPath).map (PathLaws.Cadlag.profileProjection lam.1)
    rw [hprojection, ← mu_unique β lam _ _ hν hm₀, Measure.map_map]
    · rfl
    · exact ContinuousMap.measurable_iff_eval.mpr fun x => Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval x).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
    · exact measurable_subtype_coe
  let : IsProbabilityMeasure pM := (Measure.isProbabilityMeasure_map_iff hco.measurable.aemeasurable).1
    (hpmap.symm ▸ (inferInstance : IsProbabilityMeasure p₀))
  have hUF : IdentDistrib (F ∘ U) J pM (θ : Measure HorizonPath) := by
    apply PathLaws.identDistrib_continuous_of_fin_eval (hF.comp hU).aemeasurable hJ.aemeasurable
    intro n y
    let E := fun (ω : NullMeasurableSpace HermiteSobolev.HDual P.1) (j : Fin n) (i : Fin k) =>
      B ω (d i) .plus ((0, 0), (0, β.1 ^ 2 * y j)) / β.1
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    have hh := (busemann_horizon_finite_height_law ι P W hW hrecall Z hZ B hB β θ hθ k lam n y).comp
      (Measurable.of_eval fun j => Measurable.of_eval fun i =>
        (measurable_pi_apply j).comp (measurable_pi_apply i))
    change IdentDistrib E (fun f j => J f (y j)) p₀ (θ : Measure HorizonPath) at hh
    have htarget : HasLaw (fun f j => J f (y j))
        ((θ : Measure HorizonPath).map (fun f j => J f (y j))) θ :=
      ⟨hh.aemeasurable_snd, rfl⟩
    have hh' := (hh.symm.hasLaw htarget).comp hco.hasLaw
    exact (hh'.congr (by
      filter_upwards [hU0] with ω hω
      funext j i
      exact hω (y j) i)).identDistrib htarget
  have hUmap : Q.map (fun p : ℝ → HeightSlopeState lam.1 => p 0) = pM.map U := by
    change (Q₁.map L).map _ = _
    rw [Measure.map_map (measurable_pi_apply 0) hLm, hQ₁map,
      Measure.map_map ((measurable_pi_apply 0).comp hLm) hmp.measurable]
    rfl
  have heq : (pM.map U).map F = (ν : Measure (HeightSlopeState lam.1)).map F := by
    rw [Measure.map_map hF hU, hUF.map_eq, hfiniteν]
  have hQzero : Q.map (fun p : ℝ → HeightSlopeState lam.1 => p 0) = ν := by
    rw [hUmap]
    apply Measure.ext
    intro A hA
    have hA' : MeasurableSet[(borel C(ℝ, Fin k → ℝ)).comap F] A := hFc.symm ▸ hA
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
    rw [← Measure.map_apply hF hC, heq, Measure.map_apply hF hC]
  -- At the cut, both systems have the same joint law of the full density tuple
  -- and the restricted physical Green field.
  let den (f : HeightSlopeState lam.1) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (f.1 i).1)
  have hden : Measurable den := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    refine Measurable.of_eval fun i => Real.measurable_exp.comp (measurable_const.mul ?_)
    exact (ContinuousMap.measurable_eval x).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_subtype_coe))
  let A : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → C(TupleFutureGreenDomain 0, ℝ) :=
    fun z => z.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hA : Measurable A := (ContinuousMap.continuous_precomp _).measurable
  let T : C(TupleFutureGreenDomain 0, ℝ) → C(TupleFutureGreenDomain 0, ℝ) :=
    fun z => β.1 ^ 2 • z.comp
      ⟨fun q => ⟨⟨(β.1 ^ 4 * q.1.1.1, β.1 ^ 2 * q.1.1.2.1,
        β.1 ^ 4 * q.1.1.2.2.1, β.1 ^ 2 * q.1.1.2.2.2),
        mul_lt_mul_of_pos_left q.1.2 (pow_pos β.2 4)⟩,
        mul_nonneg (pow_nonneg β.2.le _) q.2⟩, by
          apply Continuous.subtype_mk
          exact Continuous.subtype_mk (by fun_prop) _⟩
  let : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
      continuous_snd.snd.fst).locallyCompactSpace
  let : LocallyCompactSpace (TupleFutureGreenDomain 0) :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  have hT : Measurable T := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  let g (ω : NullMeasurableSpace HermiteSobolev.HDual P.1) := tupleFutureGreen (Z ω) 0
  let gΩ (ω : Ω) := A (GreensCDRP.sheGreen (ZΩ ω) β.1)
  have hgm : Measurable g := hA.comp
    (@measurable_green_field (NullMeasurableSpace HermiteSobolev.HDual P.1) _ Z
      (GreensCDRP.isNormalizedGreenField_completion hZ).1 1)
  have hgΩ : Measurable gΩ := hA.comp (measurable_green_field ZΩ hZΩ.1 β.1)
  have hgLaw : p₀.map (T ∘ g) = μ.map gΩ := by
    have hWc := GreensCDRP.isWhiteNoise_completion hW
    have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
    have hgβ := (normalizedGreenField_identDistrib_of_whiteNoise μ p₀ WΩ W hWΩ hWc
      ZΩ Z hZΩ hZc).comp (measurable_green_field id measurable_id β.1)
    have hscale := she_green_unit_temperature_law_provider p₀ W hWc Z hZc β.1 β.2
    exact ((hgβ.trans hscale).comp hA).map_eq.symm
  let e (v : Fin k → AppendixCExtension.State) :=
    PathLaws.WholeLine.bundleProfiles (fun i =>
      ⟨fun x => (v i).1.1 (β.1 ^ 2 * x), (v i).1.2.1.comp (continuous_const.mul continuous_id)⟩)
  have hem : Measurable e := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    apply Measurable.of_eval
    intro i
    have hc : Continuous (fun p : AppendixCExtension.State =>
        Real.exp ((logDensityState p).1.1 (β.1 ^ 2 * x))) := by
      have hev : Continuous (fun p : HeightProfile => p.1 (β.1 ^ 2 * x)) := by
        apply continuous_iff_le_induced.mpr
        have h := (continuous_eval_const (β.1 ^ 2 * x) :
          Continuous (fun f : C(ℝ, ℝ) => f (β.1 ^ 2 * x))).comp
          (show Continuous (fun p : HeightProfile => (⟨p.1, p.2.1⟩ : C(ℝ, ℝ))) by
            apply continuous_iff_le_induced.mpr
            change GreensCDRP.ckpzTopology ≤ _
            rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
            exact inf_le_left)
        exact continuous_iff_le_induced.mp h
      exact (hev.comp (continuous_subtype_val.comp
        exp_log_homeomorphisms_provider.2.2.2.2.2.2.2)).rexp
    have h := hc.measurable.comp (measurable_pi_apply i :
      Measurable (fun v : Fin k → AppendixCExtension.State => v i))
    convert h using 1
    funext v
    exact (Real.exp_log ((v i).1.2.2.1 _)).symm
  have hT0 : ∀ᵐ ω ∂pM, e (D ω 0) = den (U ω) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (hL 0)] with ω hω
    ext x i
    have he := hω x i
    change (U ω).1 i x = Real.log ((D ω (β.1 ^ 4 * 0) i).1.1 (β.1 ^ 2 * x)) / β.1 at he
    rw [mul_zero] at he
    change (D ω 0 i).1.1 (β.1 ^ 2 * x) = Real.exp (β.1 * (U ω).1 i x)
    rw [he, mul_div_cancel₀ _ β.2.ne', Real.exp_log ((D ω 0 i).1.2.2.1 _)]
  have hcprod : pM.map (fun ω : M => (den (U ω), T (g ω.1))) =
      ((ν : Measure (HeightSlopeState lam.1)).map den).prod (μ.map gΩ) := by
    have hpair : Measurable (fun ω : M => (D ω 0, g ω.1)) :=
      ((measurable_pi_apply (0 : ℝ)).comp hD).prodMk (hgm.comp measurable_subtype_coe)
    have htLaw : busemannTupleTimeLaw P.1 B d 0 = pM.map (fun ω : M => D ω 0) :=
      Measure.map_map (measurable_pi_apply (0 : ℝ)) hD
    let : IsProbabilityMeasure (busemannTupleTimeLaw P.1 B d 0) := htLaw.symm ▸
      (Measure.isProbabilityMeasure_map_iff
        (((measurable_pi_apply (0 : ℝ)).comp hD).aemeasurable)).2 inferInstance
    have heLaw : (busemannTupleTimeLaw P.1 B d 0).map e =
        (ν : Measure (HeightSlopeState lam.1)).map den := by
      rw [htLaw]
      have hz : Measurable (fun ω : M => D ω 0) := (measurable_pi_apply (0 : ℝ)).comp hD
      rw [Measure.map_map hem hz]
      change pM.map (fun ω : M => e (D ω 0)) = _
      rw [Measure.map_congr hT0]
      change pM.map (den ∘ U) = _
      rw [← Measure.map_map hden hU, ← hUmap, hQzero]
    have hLaw := congrArg (Measure.map (Prod.map e T)) hcut
    change (pM.map (fun ω : M => (D ω 0, g ω.1))).map (Prod.map e T) =
      ((busemannTupleTimeLaw P.1 B d 0).prod (p₀.map g)).map (Prod.map e T) at hLaw
    rw [Measure.map_map (hem.prodMap hT) hpair, ← Measure.map_prod_map _ _ hem hT,
      heLaw, Measure.map_map hT hgm, hgLaw] at hLaw
    rw [← hLaw]
    apply Measure.map_congr
    filter_upwards [hT0] with ω hω
    exact Prod.ext hω.symm rfl
  -- A single measurable readout acts on both input laws at time zero and at
  -- positive times. Each positive-time evaluation needs just one spatial slab.
  let slab (t : ℝ≥0) (ht : 0 < (t : ℝ))
      (g : C(TupleFutureGreenDomain 0, ℝ)) : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
    g.comp ⟨fun q => ⟨⟨(0, q.1.2.1, t, q.1.2.2.2), ht⟩, le_rfl⟩, by fun_prop⟩
  have hmSlab (t : ℝ≥0) (ht : 0 < (t : ℝ)) : Measurable (slab t ht) :=
    (ContinuousMap.continuous_precomp _).measurable
  let I := ℝ≥0 × ℝ × Fin k
  let X := C(ℝ, Fin k → ℝ) × C(TupleFutureGreenDomain 0, ℝ)
  let read (q : I) (p : X) :=
    if ht : 0 < (q.1 : ℝ) then
      normalizedSheFiniteEvaluation (k := k) (q.1 : ℝ) ht (fun _ : Fin 1 => q.2.1)
        (slab q.1 ht p.2, p.1) q.2.2 0
    else p.1 q.2.1 q.2.2
  have hRead (q : I) : Measurable (read q) := by
    by_cases ht : 0 < (q.1 : ℝ)
    · simp only [read, dite_eq_left ht]
      exact (measurable_pi_apply (0 : Fin 1)).comp ((measurable_pi_apply q.2.2).comp
        ((measurable_normalizedSheFiniteEvaluation (k := k) _ ht (fun _ : Fin 1 => q.2.1)).comp
          (((hmSlab q.1 ht).comp measurable_snd).prodMk measurable_fst)))
    · simp only [read, dite_eq_right ht]
      exact (measurable_pi_apply q.2.2).comp ((ContinuousMap.measurable_eval q.2.1).comp measurable_fst)
  let ref (ω : M) (t : ℝ≥0) := L (H (D ω)) t
  let act (p : Ω × HeightSlopeState lam.1) (t : ℝ≥0) := S p.1 t p.2
  let XR (ω : M) : X := (den (U ω), T (g ω.1))
  let XA (p : Ω × HeightSlopeState lam.1) : X := (den p.2, gΩ p.1)
  let pA := μ.prod (ν : Measure (HeightSlopeState lam.1))
  have hXR : Measurable XR := (hden.comp hU).prodMk (hT.comp (hgm.comp measurable_subtype_coe))
  have hXA : Measurable XA := (hden.comp measurable_snd).prodMk (hgΩ.comp measurable_fst)
  have hInputs : pM.map XR = pA.map XA := by
    rw [show pM.map XR = _ from hcprod]
    unfold pA
    have he : XA = Prod.swap ∘ Prod.map gΩ den := rfl
    rw [he, ← Measure.map_map measurable_swap (hgΩ.prodMap hden),
      ← Measure.map_prod_map _ _ hgΩ hden, Measure.prod_swap]
  have hRef (q : I) : ∀ᵐ ω ∂pM, Real.exp (β.1 * (ref ω q.1).1 q.2.2 q.2.1) =
      read q (XR ω) := by
    rcases eq_zero_or_pos q.1 with h0 | ht
    · have hz : ¬0 < (q.1 : ℝ) := by simp only [h0, NNReal.coe_zero, lt_self_iff_false, not_false_eq_true]
      exact Eventually.of_forall fun ω => by
        rw [show read q (XR ω) = (den (U ω)) q.2.1 q.2.2 by simp only [read, dite_eq_right hz, XR]]
        change Real.exp (β.1 * (L (H (D ω)) (q.1 : ℝ)).1 q.2.2 q.2.1) =
          Real.exp (β.1 * (L (H (D ω)) 0).1 q.2.2 q.2.1)
        rw [h0, NNReal.coe_zero]
    · have ht' : 0 < (q.1 : ℝ) := ht
      filter_upwards [hmp.quasiMeasurePreserving.ae (hL q.1), hT0,
        hco.quasiMeasurePreserving.ae hreference] with ω hω hdenω hrω
      have hv := hω q.2.1 q.2.2
      change (ref ω q.1).1 q.2.2 q.2.1 =
        Real.log (Real.exp (B ω.1 (d q.2.2) .minus
          ((β.1 ^ 4 * q.1, 0), (β.1 ^ 4 * q.1, β.1 ^ 2 * q.2.1)))) / β.1 at hv
      rw [hv, Real.log_exp, mul_div_cancel₀ _ β.2.ne']
      obtain ⟨_, _, _, _, _, _, hratio⟩ := hrω q.1 ht' q.2.2 q.2.1
      rw [show read q (XR ω) = normalizedSheFiniteEvaluation (k := k) (q.1 : ℝ) ht'
          (fun _ : Fin 1 => q.2.1) (slab q.1 ht' (T (g ω.1)), den (U ω)) q.2.2 0 by
        simp only [read, dite_eq_left ht', XR]]
      rw [← hdenω, hratio]
      unfold normalizedSheFiniteEvaluation
      congr 1 <;> apply integral_congr_ae <;> exact Eventually.of_forall fun _ => mul_comm _ _
  have hActZero : ∀ᵐ p ∂pA, act p 0 = p.2 := by
    have hAz : Measurable (fun p : Ω × HeightSlopeState lam.1 => act p 0) := hSm _
    have hm : MeasurableSet {p : Ω × HeightSlopeState lam.1 | act p 0 = p.2} := by
      have hme : MeasurableSet {p : Ω × HeightSlopeState lam.1 | F (act p 0) = F p.2} :=
        measurableSet_eq_fun (hF.comp hAz) (hF.comp measurable_snd)
      have he : {p : Ω × HeightSlopeState lam.1 | F (act p 0) = F p.2} =
          {p : Ω × HeightSlopeState lam.1 | act p 0 = p.2} := by
        ext p
        change F (act p 0) = F p.2 ↔ act p 0 = p.2
        refine ⟨fun h => Subtype.ext (funext fun i => Subtype.ext (ContinuousMap.ext fun x => ?_)),
          congrArg F⟩
        exact congrFun (congrArg (fun f : C(ℝ, Fin k → ℝ) => f x) h) i
      exact he ▸ hme
    apply (Measure.ae_prod_iff_ae_ae hm).2
    apply (Measure.ae_ae_comm hm).2
    exact Eventually.of_forall fun a => (hS a).mono fun ω hω => by
      rcases hω 0 with ⟨_, hz⟩ | ⟨hp, _⟩
      · exact Subtype.ext hz
      · exact (lt_irrefl (0 : ℝ) hp).elim
  have hAct (q : I) : ∀ᵐ p ∂pA, Real.exp (β.1 * (act p q.1).1 q.2.2 q.2.1) =
      read q (XA p) := by
    rcases eq_zero_or_pos q.1 with h0 | ht
    · have hz : ¬0 < (q.1 : ℝ) := by simp only [h0, NNReal.coe_zero, lt_self_iff_false, not_false_eq_true]
      filter_upwards [hActZero] with p hp
      rw [show read q (XA p) = (den p.2) q.2.1 q.2.2 by simp only [read, dite_eq_right hz, XA]]
      rw [h0, hp]
      rfl
    · have ht' : 0 < (q.1 : ℝ) := ht
      filter_upwards [hfinite 1 1 (fun _ => q.1) (fun _ => ht') (fun _ => q.2.1)] with p hp
      have he := congrFun (congrFun (hp (0 : Fin 1)) q.2.2) (0 : Fin 1)
      change Real.exp (β.1 * (act p q.1).1 q.2.2 q.2.1) = _ at he
      refine he.trans ?_
      simp only [read, dite_eq_left ht', XA]
      unfold normalizedSheFiniteEvaluation
      rfl
  let C (p : ℝ≥0 → HeightSlopeState lam.1) (q : I) :=
    Real.exp (β.1 * (p q.1).1 q.2.2 q.2.1)
  have hC : Measurable C := Measurable.of_eval fun q => Real.measurable_exp.comp
    (measurable_const.mul ((ContinuousMap.measurable_eval q.2.1).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply q.2.2).comp
        (measurable_subtype_coe.comp (measurable_pi_apply q.1))))))
  have hCexact : MeasurableSpace.pi.comap C =
      (inferInstance : MeasurableSpace (ℝ≥0 → HeightSlopeState lam.1)) := by
    apply le_antisymm hC.comap_le
    have hh : @Measurable _ _ (MeasurableSpace.pi.comap C) inferInstance id := by
      let : MeasurableSpace (ℝ≥0 → HeightSlopeState lam.1) := MeasurableSpace.pi.comap C
      apply Measurable.of_eval
      intro t
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro i
      apply Measurable.subtype_mk
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      have hm := (Real.measurable_log.comp ((measurable_pi_apply ((t, x, i) : I)).comp
        (comap_measurable C))).div_const β.1
      convert hm using 1
      funext p
      change (p t).1 i x = Real.log (Real.exp (β.1 * (p t).1 i x)) / β.1
      rw [Real.log_exp, mul_div_cancel_left₀ _ β.2.ne']
    simpa only [MeasurableSpace.comap_id] using hh.comap_le
  have href : Measurable ref := Measurable.of_eval fun t =>
    (measurable_pi_apply (t : ℝ)).comp (hLm.comp hmp.measurable)
  have hact : Measurable act := Measurable.of_eval hSm
  have hMap : (pM.map ref).map C = (pA.map act).map C := by
    let marg (J : Finset I) := ((pA.map act).map C).map J.restrict
    have hProjA : IsProjectiveLimit ((pA.map act).map C) marg := fun _ => rfl
    have hProjR : IsProjectiveLimit ((pM.map ref).map C) marg := by
      intro J
      let R (v : X) (q : J) := read q.1 v
      have hRm : Measurable R := Measurable.of_eval fun q => hRead q.1
      have hρ : (J.restrict ∘ C ∘ ref) =ᵐ[pM] R ∘ XR := by
        have he : ∀ᵐ ω ∂pM, ∀ q : J, C (ref ω) q.1 = read q.1 (XR ω) :=
          ae_all_iff.mpr fun q => hRef q.1
        exact he.mono fun _ h => funext h
      have hα : (J.restrict ∘ C ∘ act) =ᵐ[pA] R ∘ XA := by
        have he : ∀ᵐ p ∂pA, ∀ q : J, C (act p) q.1 = read q.1 (XA p) :=
          ae_all_iff.mpr fun q => hAct q.1
        exact he.mono fun _ h => funext h
      change (((pM.map ref).map C).map J.restrict) = (((pA.map act).map C).map J.restrict)
      rw [Measure.map_map hC href, Measure.map_map (Finset.measurable_restrict J) (hC.comp href),
        Measure.map_map hC hact, Measure.map_map (Finset.measurable_restrict J) (hC.comp hact),
        Measure.map_congr hρ, Measure.map_congr hα,
        ← Measure.map_map hRm hXR, ← Measure.map_map hRm hXA, hInputs]
    have (J : Finset I) : IsFiniteMeasure (marg J) := by
      dsimp only [marg, pA]
      infer_instance
    exact hProjR.unique hProjA
  refine ⟨Q, hQprob, hQshift, hQerg, hQzero, ?_⟩
  let restrict (p : ℝ → HeightSlopeState lam.1) (t : ℝ≥0) := p t
  have hrestrict : Measurable restrict := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  change (Q₁.map L).map restrict = pA.map act
  rw [Measure.map_map hrestrict hLm, hQ₁map, Measure.map_map (hrestrict.comp hLm) hmp.measurable]
  change pM.map ref = pA.map act
  apply Measure.ext
  intro E hE
  have hE' : MeasurableSet[MeasurableSpace.pi.comap C] E := hCexact.symm ▸ hE
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE'
  rw [← Measure.map_apply hC hA, hMap, Measure.map_apply hC hA]

end KPZHorizon

end
