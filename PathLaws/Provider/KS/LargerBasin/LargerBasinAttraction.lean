module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
import PathLaws.Provider.KS.LargerBasin.LargerBasinAttractionAux
import PathLaws.Frozen.KS.PairAttraction.PairPullbackLimit
import PathLaws.Frozen.KS.PairAttraction.PairStationaryDatumMem
import PathLaws.Frozen.KS.PairAttraction.PinnedPairIdentDistribIffExp
import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
import KPZInvariance.SettingAux
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelSemigroup
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller
import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolutionMeasurable
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateKernel
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateStateHomeomorph
import PathLaws.Frozen.KS.ProjectedFeller.OccupationLimitInvariant
import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamplesProbability
import PathLaws.Frozen.KS.Spaces.YBorel
import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatumMemInitialDataClassIff
import KPZHorizon.Frozen.SHE.InvariantLaw.SheInvariantLawUnique
import KPZHorizon.Frozen.SHE.BusemannHorizon.SheBusemannHorizonLaw
import KPZHorizon.SemiDiscrete
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.Noise.SigmaBasic
import KPZErgodicity.Frozen.Main.GreenReconstruction.ExistsOriginalNoiseBusemann
import GreensCDRP.Frozen.CanonicalNoise.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
import HermiteSobolev.Frozen.Gaussian.ExistsUniqueCanonicalLaw
import HermiteSobolev.Frozen.Gaussian.ExistsWhiteNoiseExtension
import HermiteSobolev.Frozen.Space.ExistsUniqueInclusion

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity KPZHorizon MeasureTheory PathLaws.Queues
  ProbabilityTheory Set Topology ProjectedFeller
open HermiteSobolev (Inclusion CanonicalMeasure HDual evaluation completedSigma completedMeasure
  exists_unique_inclusion exists_unique_canonical_law exists_white_noise_extension)
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances PathLaws.KS.ProjectedFeller
  PathLaws.KS.PairAttractionInstances BoundedContinuousFunction

private theorem affine_height_mem (lam : ℝ) : (fun x : ℝ => lam * x) ∈ ckpz := by
  let f : C(ℝ, ℝ) := ⟨fun x => lam * x, continuous_const.mul continuous_id⟩
  have hBound (x : ℝ) : f x ≤ 0 + |lam| * |x| := by
    change lam * x ≤ 0 + |lam| * |x|
    rw [zero_add, ← abs_mul]
    exact le_abs_self _
  exact ⟨f.continuous, fun a ha =>
    (KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 |lam| hBound a ha).lintegral_lt_top⟩

private theorem affine_height_slope (lam : ℝ) :
    Tendsto (fun x : ℝ => lam * x / x) atTop (𝓝 lam) ∧
    Tendsto (fun x : ℝ => lam * x / x) atBot (𝓝 lam) :=
  ⟨tendsto_const_nhds.congr' ((eventually_ne_atTop (0 : ℝ)).mono
    fun _ hx => (mul_div_cancel_right₀ lam hx).symm),
    tendsto_const_nhds.congr' ((eventually_ne_atBot (0 : ℝ)).mono
      fun _ hx => (mul_div_cancel_right₀ lam hx).symm)⟩

/-- The full-probability restriction in `prop:projected-feller` preserves the original sample law
under subtype inclusion, by `physicalSamples_probability`. -/
private theorem map_regularSampleLaw_subtype {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    (P.comap (Subtype.val : physicalSamples P Z → Ω)).map Subtype.val = P := by
  have hmeas : MeasurableSet (physicalSamples P Z) := (measurableSet_toMeasurable _ _).compl
  rw [map_comap_subtype_coe hmeas]
  apply Measure.restrict_eq_self_of_ae_mem
  let := physicalSamples_probability P Z W hW hZ
  have hmass : P (physicalSamples P Z) = 1 := by
    simpa only [comap_subtype_coe_apply hmeas, Set.image_univ, Subtype.range_coe] using
      (measure_univ : (P.comap (Subtype.val : physicalSamples P Z → Ω)) univ = 1)
  apply ae_iff.mpr
  change P (physicalSamples P Z)ᶜ = 0
  rw [measure_compl hmeas (measure_ne_top _ _), hmass, measure_univ,
    tsub_self]

/-- The zero fiber of the coordinate projection in `eq:pidef`, written as a pair. -/
private noncomputable def pairStateHomeomorph :
    State (coordinateCenter (N := 2)) ≃ₜ (HeightState × HeightState) :=
  coordinateStateHomeomorph.trans (Homeomorph.piFinTwo (fun _ => HeightState))

private theorem occupationLaw_tendsto_dirac_of_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (f : E) (Q : ProbabilityMeasure E)
    (L : Ioi (0 : ℝ) → ProbabilityMeasure E)
    (hL : ∀ t, (L t).toMeasure = K (⟨t.1, t.2.le⟩, f))
    (hlim : Tendsto L atTop (𝓝 Q)) (T : ℕ → Ioi (0 : ℝ))
    (hT : Tendsto (fun n => (T n).1) atTop atTop) :
    Tendsto (fun n => occupationLaw K ⟨Measure.dirac f, inferInstance⟩ (T n)) atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let b (p : ℝ≥0 × E) := ∫ y, F y ∂K p
  have hb : Measurable b :=
    (F.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable
  let u (s : ℝ) := b (s.toNNReal, f)
  have hu : Measurable u := hb.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hbound (s : ℝ) : ‖u s‖ ≤ ‖F‖ := F.norm_integral_le_norm (K (s.toNNReal, f))
  -- Rescale the uniform observation interval to (0,1].
  have haverage (n : ℕ) :
      (∫ y, F y ∂(occupationLaw K ⟨Measure.dirac f, inferInstance⟩ (T n)).toMeasure) =
        ∫ s in Ioc (0 : ℝ) 1, u (s * (T n).1) := by
    let τ := (uniformTime (T n)).map Real.toNNReal
    change (∫ y, F y ∂((τ.toMeasure.prod (Measure.dirac f)).bind K)) = _
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (F.integrable _), Kernel.const_apply]
    change (∫ p, b p ∂(τ.toMeasure.prod (Measure.dirac f))) = _
    rw [integral_prod _ ((integrable_const ‖F‖).mono' hb.aestronglyMeasurable
      (Eventually.of_forall fun p => F.norm_integral_le_norm (K p)))]
    change (∫ s, ∫ x, b (s, x) ∂Measure.dirac f ∂τ.toMeasure) = _
    have hdirac (s : ℝ≥0) : (∫ x, b (s, x) ∂Measure.dirac f) = b (s, f) :=
      integral_dirac' _ f (hb.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hdirac]
    have hm : Measurable (fun s : ℝ≥0 => b (s, f)) :=
      hb.comp (measurable_id.prodMk measurable_const)
    rw [show τ.toMeasure = (uniformTime (T n)).toMeasure.map Real.toNNReal from rfl,
      integral_map measurable_real_toNNReal.aemeasurable hm.aestronglyMeasurable]
    change (∫ s, u s ∂(ProbabilityTheory.cond volume (Icc 0 (T n).1))) = _
    rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (T n).2.le, smul_eq_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (T n).2.le,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [zero_mul, one_mul, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_right u (a := 0) (b := 1) (T n).2.ne').symm
  -- Each positive rescaled time goes to infinity, and the test has a uniform bound.
  have hpoint : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1),
      Tendsto (fun n => u (s * (T n).1)) atTop (𝓝 (∫ y, F y ∂Q.toMeasure)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let r (n : ℕ) : Ioi (0 : ℝ) := ⟨s * (T n).1, mul_pos hs.1 (T n).2⟩
    have hr : Tendsto r atTop atTop :=
      tendsto_Ioi_atTop.mpr (hT.const_mul_atTop hs.1)
    apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim F).comp hr).congr
    intro n
    change (∫ y, F y ∂(L (r n)).toMeasure) = _
    rw [hL]
    have ht : (⟨(r n).1, (r n).2.le⟩ : ℝ≥0) = (s * (T n).1).toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ (mul_nonneg hs.1.le (T n).2.le)).symm
    rw [ht]
  have havg := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => ‖F‖)
    (Eventually.of_forall fun n => (hu.comp (measurable_id.mul_const (T n).1)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun s => hbound (s * (T n).1))
    (integrable_const _) hpoint
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at havg
  exact havg.congr fun n => (haverage n).symm

private theorem coordinateEvolution_eq_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : NormalizedGreenField Ω}
    (ω : physicalSamples P Z) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution (Z ω.1) H)
    (s t : ℝ) (hst : s ≤ t) (p : HeightState × HeightState) :
    pairStateHomeomorph
      (projectedEvolution ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl)
        P Z ω ⟨(s, t), hst⟩ (pairStateHomeomorph.symm p).1) =
      pinnedPairEvolution H s t hst (p.1.1, p.2.1) := by
  rw [(physicalEvolution_characterization_of_unique (Z ω.1) (sample_has_evolution ω)).2 H hH]
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    change _ = (physicalEvolution (Z ω.1) (sample_has_evolution ω) (p.1.1, ⟨(s,t),hst⟩)).1
      (0 + x) - (physicalEvolution (Z ω.1) (sample_has_evolution ω) (p.1.1, ⟨(s,t),hst⟩)).1 0
    rw [zero_add]
    exact (sub_eq_add_neg _ _).symm
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    change _ = (physicalEvolution (Z ω.1) (sample_has_evolution ω) (p.2.1, ⟨(s,t),hst⟩)).1
      (0 + x) - (physicalEvolution (Z ω.1) (sample_has_evolution ω) (p.2.1, ⟨(s,t),hst⟩)).1 0
    rw [zero_add]
    exact (sub_eq_add_neg _ _).symm

/-- In `prop:spatially-homog-convergence`, a forward weak limit is invariant.
Use `projectedKernel_semigroup`, `projectedKernel_feller`, and `occupation_limit_invariant`
after identifying the forward law with the coordinate projection of the shared evolution. -/
private theorem pair_forward_limit_invariant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (p : HeightState × HeightState)
    (L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState))
    (Q : ProbabilityMeasure (HeightState × HeightState))
    (hL : ∀ t, HasLaw (fun ω => forwardPair (H ω) (p.1.1, p.2.1) t) (L t).1 P)
    (hlim : Tendsto L atTop (𝓝 Q)) :
    IsInvariantMeasure (coordinateKernel (N := 2) P Z W hW hZ)
      (Q.map pairStateHomeomorph.symm) := by
  let K := coordinateKernel (N := 2) P Z W hW hZ
  let f := pairStateHomeomorph.symm p
  let : IsMarkovKernel K := kernel_probability ⊤ coordinateCenter
    (fun _ => Submodule.mem_top) (fun _ _ _ => rfl) P Z W hW hZ coordinateCenter_continuous
  let S := physicalSamples P Z
  let m := (regularSampleLaw P Z W hW hZ : Measure S)
  have hcoe : MeasurePreserving (Subtype.val : S → Ω) m P :=
    ⟨measurable_subtype_coe, map_regularSampleLaw_subtype P W hW Z hZ⟩
  -- The regular sample restriction has full measure and its unique evolution agrees with H.
  have htime (t : Ioi (0 : ℝ)) :
      ((L t).map pairStateHomeomorph.symm).toMeasure = K (⟨t.1, t.2.le⟩, f) := by
    have h := (hasLaw_map pairStateHomeomorph.symm.continuous.measurable.aemeasurable).comp
      ((hL t).comp hcoe.hasLaw)
    have heq : ∀ᵐ ω : S ∂m, pairStateHomeomorph.symm (forwardPair (H ω.1) (p.1.1, p.2.1) t) =
        projectedEvolution ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl)
          P Z ω ⟨(0, t.1), t.2.le⟩ f := by
      filter_upwards [hcoe.quasiMeasurePreserving.ae hH] with ω hω
      exact (pairStateHomeomorph.symm_apply_eq.mpr
        (coordinateEvolution_eq_pair ω (H ω.1) hω 0 t.1 t.2.le p).symm)
    rw [ProbabilityMeasure.toMeasure_map]
    refine h.map_eq.symm.trans ?_
    exact Measure.map_congr heq
  have hweak := ((ProbabilityMeasure.continuous_map
    pairStateHomeomorph.symm.continuous).tendsto Q).comp hlim
  let T (n : ℕ) : Ioi (0 : ℝ) := ⟨((n + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩
  have hT : Tendsto (fun n => (T n).1) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  -- The weak limit of the occupation laws is invariant by the Feller argument.
  have havg := occupationLaw_tendsto_dirac_of_tendsto K f _ _ htime hweak T hT
  obtain ⟨hzero, hcomp⟩ := projectedKernel_semigroup ⊤ coordinateCenter
    (fun _ => Submodule.mem_top) (fun _ _ _ => rfl) P Z W hW hZ coordinateCenter_continuous
  have hFeller := projectedKernel_feller (N := 2) ⊤ coordinateCenter
    (fun _ => Submodule.mem_top) (fun _ _ _ => rfl) P Z W hW hZ coordinateCenter_continuous
  let : PolishSpace (State (coordinateCenter (N := 2))) :=
    pairStateHomeomorph.isClosedEmbedding.polishSpace
  exact occupation_limit_invariant K hzero hcomp hFeller _ T hT _ havg

/-- The coordinate densities for KH `thm:SHE_Buse_unique` at unit temperature. -/
private noncomputable def coordinateDensity (p : State (coordinateCenter (N := 2)))
    (i : Fin 2) (x : ℝ) : AppendixC.PositiveReal :=
  ⟨Real.exp ((p.1 i).1 x), Real.exp_pos _⟩

/-- Read the pinned heights of `eq:pidef` as the positive densities of `eq:KPZ`. -/
private theorem expPinnedPair_coordinate (p : State (coordinateCenter (N := 2)))
    (x : ℝ) (i : Fin 2) :
    expPinnedPair (pairStateHomeomorph p) x i = coordinateDensity p i x := by
  fin_cases i <;> rfl

/-- The compact-open density readout for KH `thm:SHE_Buse_unique` is measurable. -/
private theorem measurable_coordinateDensity_path :
    Measurable (expPinnedPair ∘ pairStateHomeomorph) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  apply Measurable.of_eval
  intro i
  simp only [Function.comp_apply, expPinnedPair_coordinate]
  exact (Real.continuous_exp.comp ((continuous_height_eval x).comp
    ((continuous_apply i).comp continuous_subtype_val))).measurable

/-- The coordinate density readout in the function sigma algebra of KH
`thm:SHE_Buse_unique`. -/
private theorem measurable_coordinateDensity_readout :
    @Measurable _ _ inferInstance (KPZHorizon.sheTupleFunctionSigma 2)
      (fun p x i => (coordinateDensity p i x : ℝ)) := by
  let j : C(ℝ, Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun f x i => f x i
  have mj : @Measurable _ _ inferInstance (KPZHorizon.sheTupleFunctionSigma 2) j := by
    intro s hs
    change @MeasurableSet C(ℝ, Fin 2 → ℝ) (borel C(ℝ, Fin 2 → ℝ)) (j ⁻¹' s) at hs
    exact (BorelSpace.measurable_eq (α := C(ℝ, Fin 2 → ℝ))).symm ▸ hs
  have he : j ∘ expPinnedPair ∘ pairStateHomeomorph =
      fun p x i => (coordinateDensity p i x : ℝ) :=
    funext fun p => funext fun x => funext fun i => expPinnedPair_coordinate p x i
  rw [← he]
  exact mj.comp measurable_coordinateDensity_path

/-- Passage from `IsInvariantMeasure` for the coordinate kernel of
`prop:projected-feller` to `she_tuple_invariant_law` in KH `thm:SHE_Buse_unique`. -/
private theorem coordinate_invariance_to_she
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (Q : ProbabilityMeasure (State (coordinateCenter (N := 2))))
    (hQ : IsInvariantMeasure (coordinateKernel P Z W hW hZ) Q) :
    KPZHorizon.she_tuple_invariant_law
      (Q.toMeasure.prod (regularSampleLaw P Z W hW hZ).toMeasure)
      (fun p => Z p.2.1) PathLaws.Queues.unitTemperature (coordinateDensity ∘ Prod.fst) := by
  intro t ht
  let S := physicalSamples P Z
  let m := (regularSampleLaw P Z W hW hZ : Measure S)
  let R := Q.toMeasure.prod m
  let K := coordinateKernel (N := 2) P Z W hW hZ
  let a : ℝ≥0 := ⟨t, ht.le⟩
  let V (p : State (coordinateCenter (N := 2)) × S) :=
    projectedEvolution ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl)
      P Z p.2 ⟨(0, t), ht.le⟩ p.1.1
  have mV : Measurable V :=
    (projectedEvolution_measurable ⊤ coordinateCenter (fun _ => Submodule.mem_top)
      (fun _ _ _ => rfl) P Z hZ.1 coordinateCenter_continuous).comp
      (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  -- Integrating each time-slice law over the independent start is kernel composition.
  have hmap : R.map V = Q.toMeasure.bind (timeSlice K a) := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply mV hA, Measure.prod_apply (mV hA),
      Measure.bind_apply hA (timeSlice K a).measurable.aemeasurable]
    refine lintegral_congr fun f => ?_
    change _ = (m.map (fun ω => V (f, ω))) A
    exact (Measure.map_apply (f := fun ω => V (f, ω))
      (mV.comp measurable_prodMk_left) hA).symm
  have hstat : HasLaw V Q.toMeasure R := ⟨mV.aemeasurable, hmap.trans (hQ a)⟩
  let U := expPinnedPair ∘ pairStateHomeomorph ∘ V
  refine ⟨U, Eventually.of_forall fun p y i => ?_, ?_⟩
  · -- The two guarded physical integrals give the normalized positive SHE solution.
    let H := physicalEvolution (Z p.2.1) (sample_has_evolution p.2)
    have hH := (physicalEvolution_characterization_of_unique _ (sample_has_evolution p.2)).1
    obtain ⟨hiy, hpy, hey⟩ := hH.2.1 (p.1.1 i) 0 t ht y
    obtain ⟨hi0, hp0, he0⟩ := hH.2.1 (p.1.1 i) 0 t ht 0
    refine ⟨ht, ht, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [coordinateDensity, Function.comp_apply, physicalGreen,
      PathLaws.Queues.unitTemperature, sheGreen, ContinuousMap.coe_mk, mul_comm] using hiy
    · simpa only [coordinateDensity, Function.comp_apply, physicalGreen,
      PathLaws.Queues.unitTemperature, sheGreen, ContinuousMap.coe_mk, mul_comm] using hi0
    · simpa only [coordinateDensity, Function.comp_apply, physicalGreen,
      PathLaws.Queues.unitTemperature, sheGreen, ContinuousMap.coe_mk, mul_comm] using hpy
    · simpa only [coordinateDensity, Function.comp_apply, physicalGreen,
      PathLaws.Queues.unitTemperature, sheGreen, ContinuousMap.coe_mk, mul_comm] using hp0
    · rw [show U p y i = coordinateDensity (V p) i y from expPinnedPair_coordinate _ _ _]
      change Real.exp ((H (p.1.1 i, ⟨(0, t), ht.le⟩)).1 y +
        -(H (p.1.1 i, ⟨(0, t), ht.le⟩)).1 0) = _
      rw [← sub_eq_add_neg, hey, he0, Real.exp_sub, Real.exp_log hpy, Real.exp_log hp0]
      simp only [coordinateDensity, Function.comp_apply, physicalGreen,
      PathLaws.Queues.unitTemperature, sheGreen, ContinuousMap.coe_mk, mul_comm]
  · -- Read the invariant projected height law as a function-valued density law.
    let : MeasurableSpace (ℝ → Fin 2 → ℝ) := KPZHorizon.sheTupleFunctionSigma 2
    have hfst : HasLaw (Prod.fst : _ × S → _) Q.toMeasure R := measurePreserving_fst.hasLaw
    have h := (hstat.identDistrib hfst).comp measurable_coordinateDensity_readout
    refine (IdentDistrib.of_ae_eq h.aemeasurable_fst (Eventually.of_forall fun p => ?_)).symm.trans h
    funext x i
    exact (expPinnedPair_coordinate (V p) x i).symm

private theorem coordinateDensity_mem_static
    (p : State (coordinateCenter (N := 2))) (i : Fin 2) (lam : ℝ)
    (hdata : heightStationaryDatum (p.1 i) ∈ AppendixC.initialDataClass lam) :
    coordinateDensity p i ∈ sheStaticInitialDataClass lam := by
  have hm : Measurable (coordinateDensity p i) :=
    (Real.continuous_exp.comp (p.1 i).2.1).measurable.subtype_mk
  have hlog : AppendixC.locally_bounded_log (coordinateDensity p i) := by
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image (p.1 i).2.1.abs).isBounded.bddAbove
    refine ⟨M, fun x hx => ?_⟩
    simpa only [coordinateDensity, Real.log_exp] using hM ⟨x, hx, rfl⟩
  obtain ⟨hpos, hneg, hzero⟩ :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff lam _ hm hlog).mp hdata
  refine ⟨hm, fun K hK => ?_, hpos, hneg, hzero⟩
  obtain ⟨M, hM⟩ := hlog K hK
  exact ⟨M, fun x hx => (le_abs_self _).trans (hM x hx)⟩

private theorem horizon_density_comp_scaled
    (lam : Fin 2 → ℝ) (F : HorizonPath) :
    horizonExpProjection unitTemperature lam (horizonHeightScaledPath unitTemperature F) =
      horizonExpProjection unitTemperature lam F := by
  ext x i
  simp [horizonExpProjection, PathLaws.WholeLine.bundleProfiles, expProfile,
    horizonHeightScaledPath, unitTemperature]

private theorem horizon_density_of_busemann
    (ι : Inclusion) (Q : CanonicalMeasure ι) (W : SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise Q.1 W) (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : NormalizedGreenField HDual) (hZ : IsNormalizedGreenField Q.1 W Z)
    (B : HDual → SignedCocycle) (hB : is_original_noise_busemann Q.1 W Z B)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law unitTemperature μ) (lam : Fin 2 → ℝ) :
    @HasLaw HDual C(ℝ, Fin 2 → ℝ) (completedSigma Q.1) inferInstance
      (fun ω => sheBusemannDensityTuple unitTemperature lam (B ω))
      (μ.map (horizonExpProjection unitTemperature lam)) (completedMeasure Q.1) := by
  let : MeasurableSpace HDual := completedSigma Q.1
  obtain ⟨U, _, heq, hlaw⟩ :=
    she_busemann_horizon_law ι Q W hW hrecall Z hZ unitTemperature μ hμ B hB
  have h := hlaw.comp (measurable_horizonExpProjection unitTemperature lam)
  have hout : (horizonExpProjection unitTemperature lam ∘ U) =ᵐ[completedMeasure Q.1]
      fun ω => sheBusemannDensityTuple unitTemperature lam (B ω) := by
    filter_upwards [heq] with ω hω
    ext x i
    change Real.exp (1 * (U ω).1 (lam i) x) =
      Real.exp (sheScaledBusemann unitTemperature (B ω) (lam i) .plus ((0, 0), (0, x)))
    rw [one_mul, hω]
    simp only [sheBusemannHorizonProfiles, unitTemperature, one_mul]
    rfl
  refine ⟨h.aemeasurable_fst.congr hout, ?_⟩
  rw [← Measure.map_congr hout, h.map_eq]
  exact Measure.map_congr (Eventually.of_forall (horizon_density_comp_scaled lam))

/-- S, Remark 2.12 and Proposition 2.11 (`prop:spatially-homog-convergence`).
The fixed-direction limits extend attraction to the two signed stationary-data
classes, and temporal invariance gives convergence of the forward laws. Then
`prop:projected-feller` and the occupation argument give invariance, JRS Theorem
3.1(d) gives the signed slopes, and the uniqueness step of GRASS-23 Theorem
1.1 uses KH `thm:SHE_Buse_unique` and the queue law `eq:nuthetadef`. -/
theorem larger_basin_attraction_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ (F : Ω → HeightState × HeightState) (Q : ProbabilityMeasure (HeightState × HeightState)),
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
      HasLaw F Q.1 P ∧ Q.1 = nuTheta θ ∧
      (∀ᵐ ω ∂P, ∀ p ∈ pairAttractionBasin θ,
        Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω))) ∧
      ∀ p ∈ pairAttractionBasin θ, ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
        (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
        Tendsto L atTop (𝓝 Q) := by
  -- Use a pinned affine pair as the reference datum in both basins.
  let p₀ : HeightState × HeightState :=
    (⟨⟨fun x => -θ.1 * x, affine_height_mem (-θ.1)⟩, mul_zero _⟩,
      ⟨⟨fun x => θ.1 * x, affine_height_mem θ.1⟩, mul_zero _⟩)
  have hp₀ : (p₀.1.1, p₀.2.1) ∈ Y θ :=
    ⟨(affine_height_slope (-θ.1)).1, (affine_height_slope (-θ.1)).2,
      (affine_height_slope θ.1).1, (affine_height_slope θ.1).2⟩
  have hbasin := pair_stationary_datum_mem θ _ hp₀
  obtain ⟨F, mF, href⟩ := pair_pullback_limit θ P W hW Z hZ H hH
  -- The fixed-direction limits and Gaussian domination give the common larger-basin limit.
  have hlim := larger_basin_pullback_of_reference P W hW Z hZ H hH θ _ hbasin F
    (href.mono fun _ h => h _ hp₀)
  have hmeas : Measurable F :=
    mF.mono (GreensCDRP.noiseSigma_le P W hW.1 ⊥ (0 : EReal) (EReal.bot_lt_coe 0)) le_rfl
  let Q : ProbabilityMeasure (HeightState × HeightState) := ⟨P.map F, inferInstance⟩
  have hF : HasLaw F Q.1 P := hasLaw_map hmeas.aemeasurable
  have hforward : ∀ p ∈ pairAttractionBasin θ,
      ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
        (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
        Tendsto L atTop (𝓝 Q) := by
    intro p hp
    -- Translate the joint law at every duration, then pass to the weak limit using pullback convergence.
    have hshift t := larger_basin_forward_identDistrib_pullback P W hW Z hZ H hH p t
    let : (atTop : Filter (Ioi (0 : ℝ))).IsCountablyGenerated := by
      rw [atTop_Ioi_eq]
      infer_instance
    let : PolishSpace HeightProfile := ckpz_topology_polish.2
    have hweak := tendstoInDistribution_of_ae_tendsto (fun t => (hshift t).aemeasurable_snd)
      hF.aemeasurable (hlim.mono fun _ h => h p hp)
    refine ⟨fun t => ⟨P.map (fun ω => pullbackPair (H ω) p t), inferInstance⟩, ?_, hweak.tendsto⟩
    exact fun t => ⟨(hshift t).aemeasurable_fst, (hshift t).map_eq⟩
  refine ⟨F, Q, mF, hF, ?_, hlim, hforward⟩
  -- The projected Feller occupation argument applies to the larger-basin forward limit.
  obtain ⟨L, hL, hweak⟩ := hforward _ hbasin
  have hInvariant := pair_forward_limit_invariant P W hW Z hZ H hH p₀ L Q hL hweak
  -- The same limit has both signed slopes by anchored Busemann growth.
  have hslopes := larger_basin_limit_slopes P W hW Z hZ H hH θ _ hbasin F
    (hlim.mono fun _ h => h _ hbasin)
  have hQslopes : ∀ᵐ p ∂Q.toMeasure, (p.1.1, p.2.1) ∈ Y θ := by
    exact (hF.ae_iff (measurableSet_setOfPred.mp ((Y_borel θ).preimage
      (measurable_subtype_coe.prodMap measurable_subtype_coe)))).mp hslopes
  -- Choose a canonical Busemann realization for the reference law in KH uniqueness.
  obtain ⟨j, hj, _⟩ := exists_unique_inclusion
  let ι : Inclusion := ⟨j, hj⟩
  obtain ⟨P₀, hP₀, _⟩ := exists_unique_canonical_law ι
  let Q₀ : CanonicalMeasure ι := ⟨P₀, hP₀⟩
  let : IsProbabilityMeasure Q₀.1 := hP₀.1
  obtain ⟨W₀, hW₀', hrecall⟩ := exists_white_noise_extension ι Q₀
  have hW₀ := (hermiteSobolev_isWhiteNoise_iff Q₀.1 W₀).mp hW₀'
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.exists_regular_normalizedGreenField HDual Q₀.1 W₀ hW₀
  obtain ⟨B, hB⟩ := KPZErgodicity.exists_original_noise_busemann ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀
  -- Independently sample an invariant initial state and a regular noise realization.
  let Q' := Q.map pairStateHomeomorph.symm
  let S := physicalSamples P Z
  let m := (regularSampleLaw P Z W hW hZ : Measure S)
  let R := Q'.toMeasure.prod m
  let noiseSample (p : State (coordinateCenter (N := 2)) × S) := p.2.1
  have hn : MeasurePreserving noiseSample R P :=
    (show MeasurePreserving (Subtype.val : S → Ω) m P from
      ⟨measurable_subtype_coe, map_regularSampleLaw_subtype P W hW Z hZ⟩).comp
      measurePreserving_snd
  let W' : SpaceTimeNoise _ := fun f => W f ∘ noiseSample
  let Z' := Z ∘ noiseSample
  have hW' : GreensCDRP.IsWhiteNoise R W' := isWhiteNoise_comp_measurePreserving hn hW
  have hZ' : IsNormalizedGreenField R W' Z' := isNormalizedGreenField_comp_measurePreserving hn hZ
  have hpair : HasLaw (pairStateHomeomorph ∘ Prod.fst : _ × S → _) Q.toMeasure R := by
    have hmap : Q'.toMeasure.map pairStateHomeomorph = Q.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_map pairStateHomeomorph.continuous.measurable
          pairStateHomeomorph.symm.continuous.measurable]
      simp only [Homeomorph.self_comp_symm, Measure.map_id]
    exact (show HasLaw pairStateHomeomorph Q.toMeasure Q'.toMeasure from
      ⟨pairStateHomeomorph.continuous.measurable.aemeasurable, hmap⟩).comp
      measurePreserving_fst.hasLaw
  obtain ⟨μ, lam, hlam, hμ, hqueue⟩ := larger_basin_ks_horizon_density_law θ
  let g : (State (coordinateCenter (N := 2)) × S) → Fin 2 → ℝ → AppendixC.PositiveReal :=
    coordinateDensity ∘ Prod.fst
  have hEval (i : Fin 2) :
      Measurable (fun p : (State (coordinateCenter (N := 2)) × S) × ℝ => g p.1 i p.2) := by
    apply Measurable.subtype_mk
    have hm : Measurable (fun p : (State (coordinateCenter (N := 2)) × S) × ℝ =>
        expPinnedPair (pairStateHomeomorph p.1.1) p.2 i) :=
      (measurable_pi_apply i).comp (continuous_eval.measurable.comp
        ((measurable_coordinateDensity_path.comp
        (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    simpa only [g, Function.comp_apply, expPinnedPair_coordinate, coordinateDensity] using hm
  have hclass : ∀ᵐ p ∂ R, ∀ i, g p i ∈ sheStaticInitialDataClass (lam.1 i) := by
    have h := hpair.ae_iff (measurableSet_setOfPred.mp ((Y_borel θ).preimage
      (measurable_subtype_coe.prodMap measurable_subtype_coe)))
    filter_upwards [h.mpr hQslopes] with p hp i
    have hdata := pair_stationary_datum_mem θ _ hp
    rw [hlam]
    fin_cases i
    · exact coordinateDensity_mem_static p.1 0 (-θ.1) hdata.1
    · exact coordinateDensity_mem_static p.1 1 θ.1 hdata.2
  have hpin : ∀ᵐ p ∂ R, ∀ i, (g p i 0 : ℝ) = 1 := Eventually.of_forall fun p i => by
    change Real.exp ((p.1.1 i).1 0) = 1
    have hzero := congrFun p.1.2 i
    change (p.1.1 i).1 0 = 0 at hzero
    rw [hzero, Real.exp_zero]
  have hindep : Indep
      (MeasurableSpace.comap (fun p x i => (g p i x : ℝ)) (sheTupleFunctionSigma 2))
      (noiseSigma R W' 0 ⊤ (EReal.coe_lt_top 0)) R := by
    have hf : IndepFun (Prod.fst : _ × S → _) Prod.snd R :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    refine indep_of_indep_of_le (indep_sup_nullSigmaAlgebra_right R hf) ?_ ?_
    · let : MeasurableSpace (ℝ → Fin 2 → ℝ) := sheTupleFunctionSigma 2
      exact (measurable_coordinateDensity_readout.comp (comap_measurable Prod.fst)).comap_le
    · unfold GreensCDRP.noiseSigma
      refine sup_le_sup (iSup₂_le fun f _ => ?_) le_rfl
      exact ((hW.1 f).comp (measurable_subtype_coe.comp (comap_measurable Prod.snd))).comap_le
  -- KH uniqueness applies to the two densities at the ordered drifts (−θ, θ).
  obtain ⟨G, mG, heG, hG⟩ := she_invariant_law_unique R W' hW' Z' hZ' unitTemperature
    2 (by decide) lam.1 g hEval hclass hpin hindep
    (coordinate_invariance_to_she P W hW Z hZ Q' hInvariant)
    ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀
  have he : G =ᵐ[R] expPinnedPair ∘ pairStateHomeomorph ∘ Prod.fst := by
    filter_upwards [heG] with p hp
    ext x i
    fin_cases i <;> exact hp x _
  -- The static queue identification gives the horizon density law. Transfer it back to heights.
  have hDlaw : R.map G = μ.map (horizonExpProjection unitTemperature lam.1) := by
    let : MeasurableSpace HDual := completedSigma Q₀.1
    exact (hG B hB).map_eq.trans
      (horizon_density_of_busemann ι Q₀ W₀ hW₀ hrecall Z₀ hZ₀ B hB μ hμ lam.1).map_eq
  have hDensity : IdentDistrib (expPinnedPair ∘ pairStateHomeomorph ∘ Prod.fst)
      (expPinnedPair ∘ id) R (nuTheta θ) := by
    refine ⟨mG.aemeasurable.congr he, ?_, ?_⟩
    · have hmeas := (pinnedPair_identDistrib_iff_exp (nuTheta θ) (nuTheta θ) id id).mp
        (IdentDistrib.refl measurable_id.aemeasurable)
      exact hmeas.aemeasurable_snd
    · exact (Measure.map_congr he).symm.trans (hDlaw.trans hqueue.symm)
  exact hF.map_eq.symm.trans (hF.identDistrib hpair).map_eq |>.trans
    ((pinnedPair_identDistrib_iff_exp R (nuTheta θ) _ id).mpr hDensity).map_eq |>.trans
    Measure.map_id

end PathLaws.KS

end
