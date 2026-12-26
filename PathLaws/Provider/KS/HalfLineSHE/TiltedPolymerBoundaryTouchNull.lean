module

public import PathLaws.Frozen.KS.HalfLineSHE.PositiveBoundaryTouch
public import PathLaws.Frozen.KS.HalfLineGrid.IsTiltedPolymer
import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerPartitionWeightedAnnealed
import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeSurvival
import PathLaws.Frozen.Brownian.BrownianBridgeLawEndpointsAe
import PathLaws.LastPassage.CHScalarFirstHitSurvival

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal NNReal

private theorem measurableSet_positiveSurvival (t : Ioi (0 : ℝ)) :
    MeasurableSet (positiveSurvival t) := by
  apply IsOpen.measurableSet
  simpa only [positiveSurvival, range_subset_iff, mem_Ioi] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (t : ℝ))
      (isOpen_Ioi (a := (0 : ℝ))))

private theorem measurableSet_positiveBoundaryTouch (t : Ioi (0 : ℝ)) :
    MeasurableSet (positiveBoundaryTouch t) := by
  classical
  -- The touch event is closed-interval weak survival minus strict survival.
  have heq : positiveBoundaryTouch t =
      (⋂ u : Icc (0 : ℝ) (t : ℝ), {Y : GreensCDRP.Path 0 t | 0 ≤ Y u}) \ positiveSurvival t := by
    ext Y
    simp only [positiveBoundaryTouch, positiveSurvival, mem_ofPred_eq, mem_sdiff, mem_iInter]
    constructor
    · rintro ⟨hweak, u, hu⟩
      exact ⟨hweak, fun hstrict => (hstrict u).ne' hu⟩
    · rintro ⟨hweak, hnstrict⟩
      obtain ⟨u, hu⟩ := not_forall.mp hnstrict
      exact ⟨hweak, u, le_antisymm (le_of_not_gt hu) (hweak u)⟩
  rw [heq]
  have hweak : IsClosed (⋂ u : Icc (0 : ℝ) (t : ℝ), {Y : GreensCDRP.Path 0 t | 0 ≤ Y u}) :=
    isClosed_iInter fun u => isClosed_le continuous_const (continuous_eval_const u)
  exact hweak.measurableSet.diff (measurableSet_positiveSurvival t)

private theorem bridge_positive_boundary_touch_null (t x y : ℝ) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) :
    (bridgeLaw t x 0 y ht : Measure (GreensCDRP.Path 0 t)) (positiveBoundaryTouch ⟨t, ht⟩) = 0 := by
  let μ : Measure (GreensCDRP.Path 0 t) := bridgeLaw t x 0 y ht
  have : IsProbabilityMeasure μ := inferInstance
  let A := positiveSurvival ⟨t, ht⟩
  let B := bridgeNonnegativeEvent 0 t
  -- The sealed weak-survival formula already takes the limit through lower levels.
  have hweak : μ.real B = 1 - Real.exp (-2 * x * y / t) := by
    simpa only [ite_eq_left (And.intro hx.le hy.le), sub_zero] using
      bridge_nonnegative_survival t 0 x y ht
  -- Evaluate strict survival at level zero with the same bridge sampler.
  let T : ℝ≥0 := ⟨t, ht.le⟩
  have hstrict : μ A = ENNReal.ofReal (1 - Real.exp (-2 * x * y / t)) := by
    rw [show -2 * x * y / t = -2 * y * x / t by ring]
    exact DL.ch_scalar_bridge_strict_survival T ht y x hy hx
  have hmass : μ B = μ A := by
    rw [hstrict, ← hweak, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)]
  -- A path touching zero belongs to the difference of the two survival events.
  have hAB : A ⊆ B := fun _ hY u => (hY ⟨u, u.2.1.le, u.2.2.le⟩).le
  have htouch : positiveBoundaryTouch ⟨t, ht⟩ ⊆ B \ A := by
    rintro Y ⟨hweakY, u, hu⟩
    exact ⟨fun v => hweakY ⟨v, v.2.1.le, v.2.2.le⟩, fun hstrictY => (hstrictY u).ne' hu⟩
  apply measure_mono_null htouch
  rw [measure_sdiff hAB (measurableSet_positiveSurvival ⟨t, ht⟩).nullMeasurableSet
    (measure_ne_top μ A), hmass, tsub_self]

private theorem bridge_negative_start_boundary_touch_null (t x y : ℝ) (ht : 0 < t)
    (hy : y < 0) :
    (bridgeLaw t x 0 y ht : Measure (GreensCDRP.Path 0 t)) (positiveBoundaryTouch ⟨t, ht⟩) = 0 := by
  -- A bridge pinned at a negative starting point cannot stay nonnegative.
  have hstart := (brownianBridgeLaw_endpoints_ae DL.standardWienerPathLaw
    DL.standardWienerPathLaw_isBrownian ht y x).mono fun _ h => h.1
  refine measure_mono_null ?_ (ae_iff.mp hstart)
  intro Y hY hpin
  exact hy.not_ge (hpin ▸ hY.1 ⟨0, le_rfl, ht.le⟩)

/-- For the KS-E42 correction to Dunlap–Sørensen, `eq:limphi`, the tilted
quenched law with a positive terminal endpoint almost surely gives zero mass
to paths whose minimum is zero. -/
theorem tiltedPolymer_boundaryTouch_null_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂P,
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
      ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
      ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) θ t x ht hD hDpos Q},
        Q.1.toMeasure (positiveBoundaryTouch ⟨t, ht⟩) = 0 := by
  let T : Ioi (0 : ℝ) := ⟨t, ht⟩
  let A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A} :=
    ⟨positiveBoundaryTouch T, measurableSet_positiveBoundaryTouch T⟩
  -- The sealed annealed identity supplies the conull family and both integrability guards.
  obtain ⟨Q, hQ⟩ := tiltedPolymer_partitionWeighted_annealed P W hW Z hZ θ t x ht
  obtain ⟨hBridge, hWeight, hMass⟩ := hQ A
  -- The starting-point density gives zero mass to the remaining endpoint y = 0.
  have hBridgeZero : bridgeAnnealedEventWeight θ T x A =ᵐ[volume] 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with y hy
    have hnull : (bridgeLaw t x 0 y ht : Measure (GreensCDRP.Path 0 t)) A.1 = 0 := by
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · exact bridge_negative_start_boundary_touch_null t x y ht hneg
      · exact bridge_positive_boundary_touch_null t x y ht hx hpos
    simp only [bridgeAnnealedEventWeight, Measure.real, hnull, ENNReal.toReal_zero,
      mul_zero, Pi.zero_apply]
  have hAnnealedZero : bridgeAnnealedMass θ T x A hBridge = 0 :=
    (integral_congr_ae hBridgeZero).trans (integral_zero ℝ ℝ)
  have hWeightedZero : partitionWeightedAnnealedMass Q A hWeight = 0 :=
    hMass.trans hAnnealedZero
  -- The nonnegative weighted integrand vanishes almost everywhere on the conull carrier.
  have hnonneg (ω : Q.E) : 0 ≤ partitionWeightedEventWeight Q A ω :=
    mul_nonneg (Q.hDpos ω).le measureReal_nonneg
  have hAE := (integral_eq_zero_iff_of_nonneg hnonneg hWeight).mp hWeightedZero
  have hQuenched : ∀ᵐ ω : Q.E ∂(P.comap (Subtype.val : Q.E → Ω)),
      (Q.Q ω).toMeasure A.1 = 0 := by
    filter_upwards [hAE] with ω hω
    change tiltedPartition (Z ω) θ t x ht (Q.hD ω) * (Q.Q ω).toMeasure.real A.1 = 0 at hω
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      ((mul_eq_zero.mp hω).resolve_left (Q.hDpos ω).ne')
  -- Lift the witnesses and the nullity from the conull carrier to the original space.
  rw [← Measure.restrict_eq_self_of_ae_mem Q.hEae]
  apply (ae_restrict_iff_subtype Q.hE).mpr
  filter_upwards [hQuenched] with ω hω
  exact ⟨Q.hD ω, Q.hDpos ω, ⟨Q.Q ω, Q.hQ ω⟩, hω⟩

end PathLaws.KS

end
