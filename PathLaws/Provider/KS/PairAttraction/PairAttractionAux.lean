module

public import PathLaws.Frozen.KS.PairAttraction.PairForwardWeakLimit
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateKernel
public import PathLaws.Frozen.KS.ProjectedFeller.CoordinateStateHomeomorph
public import PathLaws.Frozen.KS.ProjectedFeller.OccupationLimitInvariant
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheTupleInvariantLaw
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelSemigroup
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelFeller
import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolutionMeasurable
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelSemigroupAux
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PathLaws.Frozen.KH.QueueScaling.UnitTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology ProjectedFeller
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances PathLaws.KS.ProjectedFeller BoundedContinuousFunction

/-- The zero fiber of the coordinate projection in `eq:pidef`, written as a pair. -/
noncomputable def pairStateHomeomorph :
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
theorem pair_forward_limit_invariant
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
noncomputable def coordinateDensity (p : State (coordinateCenter (N := 2)))
    (i : Fin 2) (x : ℝ) : AppendixC.PositiveReal :=
  ⟨Real.exp ((p.1 i).1 x), Real.exp_pos _⟩

/-- Read the pinned heights of `eq:pidef` as the positive densities of `eq:KPZ`. -/
theorem expPinnedPair_coordinate (p : State (coordinateCenter (N := 2)))
    (x : ℝ) (i : Fin 2) :
    expPinnedPair (pairStateHomeomorph p) x i = coordinateDensity p i x := by
  fin_cases i <;> rfl

/-- The compact-open density readout for KH `thm:SHE_Buse_unique` is measurable. -/
theorem measurable_coordinateDensity_path :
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
theorem measurable_coordinateDensity_readout :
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
theorem coordinate_invariance_to_she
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

end PathLaws.KS

end
