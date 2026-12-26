module

public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.BridgeGridNonnegative
import PathLaws.Frozen.KS.HalfLineGrid.InteriorMeshTimeMem
import PathLaws.Frozen.KS.HalfLineGrid.MemInteriorMeshIndices
import GreensCDRP.Frozen.Bridge.IsP2PPolymerBrownianBridgeLawZeroInverseTemperature

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

private noncomputable def meshPoint (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s)
    (i : Fin (interiorMeshIndices ε s t).card) : Icc s (t : ℝ) :=
  ⟨(interiorMeshIndices ε s t).orderEmbOfFin rfl i * (ε : ℝ),
    (interiorMeshTime_mem i).1.le, (interiorMeshTime_mem i).2.le⟩

private noncomputable def gridObservations (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s)
    (Y : GreensCDRP.Path s t) (i : Fin (interiorMeshIndices ε s t).card) : ℝ :=
  Y (meshPoint ε s t i)

private theorem measurable_gridObservations (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    Measurable (gridObservations ε s t) :=
  .of_eval fun i => ContinuousMap.measurable_eval (meshPoint ε s t i)

private theorem gridTimes_interior_eq (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s)
    (i : Fin (interiorMeshIndices ε s t).card) :
    gridTimes ε s t i.succ.castSucc = (meshPoint ε s t i : ℝ) :=
  pinnedCoordinates_interior _ _ _ i

private theorem bridgeGridNonnegative_eq_preimage (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    bridgeGridNonnegative ε s t = gridObservations ε s t ⁻¹' {w | ∀ i, 0 ≤ w i} := by
  ext Y
  constructor
  · intro h i
    exact h (meshPoint ε s t i) (interiorMeshTime_mem i) ⟨_, rfl⟩
  · intro h r hr hmesh
    obtain ⟨k, hk⟩ := hmesh
    have hkm := (mem_interiorMeshIndices (ε := ε) (t := t) k).2 (hk ▸ hr)
    have hkr : k ∈ Set.range ((interiorMeshIndices ε s t).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hkm
    obtain ⟨i, hi⟩ := hkr
    have hp : meshPoint ε s t i = r := by
      apply Subtype.ext
      change ((interiorMeshIndices ε s t).orderEmbOfFin rfl i : ℤ) * (ε : ℝ) = (r : ℝ)
      rw [hi, hk]
    rw [← hp]
    exact h i

private theorem measurable_gridHeatWeight (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (y x : ℝ) :
    Measurable (gridHeatWeight ε s t y x) := by
  unfold gridHeatWeight
  refine Finset.measurable_prod _ fun i _ => ?_
  exact (HeatKernel.continuous_heat_space _).measurable.comp
    (((measurable_pi_apply i.succ).comp (measurable_pinnedCoordinates y x)).sub
      ((measurable_pi_apply i.castSucc).comp (measurable_pinnedCoordinates y x)))

private theorem map_gridObservations (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t) :
    Measure.map (gridObservations ε s ⟨t, hst⟩) (bridgeLaw t x s y hst).toMeasure =
      volume.withDensity (fun w => ENNReal.ofReal
        (gridHeatWeight ε s ⟨t, hst⟩ y x w / G ⟨t - s, sub_pos.mpr hst⟩ (x - y))) := by
  let k := (interiorMeshIndices ε s ⟨t, hst⟩).card
  let times := gridTimes ε s ⟨t, hst⟩
  -- The padded mesh runs from s to t, with all its times in [s, t].
  have hfirst : times 0 = s := pinnedCoordinates_zero _ _ _
  have hlast : times (Fin.last (k + 1)) = t := pinnedCoordinates_last _ _ _
  have htimes : StrictMono times := gridTimes_strictMono ε s ⟨t, hst⟩
  let τ (i : Fin (k + 2)) : Icc s t :=
    ⟨times i, hfirst ▸ htimes.monotone (Fin.zero_le i),
      hlast ▸ htimes.monotone (Fin.le_last i)⟩
  have hτ : StrictMono τ := fun _ _ hij => htimes hij
  -- The sealed zero-temperature bridge law gives the marginal on the padded mesh.
  have hpolymer : IsP2PPolymer 1 0 s y t x hst (bridgeLaw t x s y hst) :=
    isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature
      DL.standardWienerPathLaw DL.standardWienerPathLaw_isBrownian s y t x hst
  obtain ⟨hden, hstep, hlaw⟩ := hpolymer k τ hτ hfirst hlast
  have hobs : (fun Y : GreensCDRP.Path s t => fun i : Fin k => Y (τ i.succ.castSucc)) =
      gridObservations ε s ⟨t, hst⟩ := by
    funext Y i
    exact congrArg Y (Subtype.ext (gridTimes_interior_eq ε s ⟨t, hst⟩ i))
  rw [hobs] at hlaw
  rw [hlaw]
  -- At z = 1 the density has just the grid heat product and the endpoint kernel.
  have hreal (i : Fin (k + 2)) : (τ i : ℝ) = times i := rfl
  simp only [p2pFiniteDimLaw, hreal, hfirst, hlast, ContinuousMap.one_apply, mul_one,
    gridHeatWeight, pinnedCoordinates, times, G]
  rfl

/-- The strict interior grid kernel is the free heat kernel times the
Brownian bridge mass of the nonnegative mesh event, as in Dunlap–Sørensen
`eq:Gepsdef` and `eq:BBrep`, with the mesh specified by KS-E41. -/
theorem GPlusGrid_eq_bridge_provider (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t) :
    MeasurableSet (bridgeGridNonnegative ε s ⟨t, hst⟩) ∧
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      GPlusGrid ε t x s y hst h / G ⟨t - s, sub_pos.mpr hst⟩ (x - y) =
        (bridgeLaw t x s y hst).toMeasure.real (bridgeGridNonnegative ε s ⟨t, hst⟩) := by
  let B := (bridgeLaw t x s y hst).toMeasure
  let obs := gridObservations ε s ⟨t, hst⟩
  let W := gridHeatWeight ε s ⟨t, hst⟩ y x
  let g := G ⟨t - s, sub_pos.mpr hst⟩ (x - y)
  let P := positiveOrthant (interiorMeshIndices ε s ⟨t, hst⟩).card
  let N : Set (Fin (interiorMeshIndices ε s ⟨t, hst⟩).card → ℝ) := {w | ∀ i, 0 ≤ w i}
  -- The path event is the inverse image of the Borel nonnegative orthant.
  have hPN : MeasurableSet P ∧ MeasurableSet N := by
    constructor
    · have heq : P = ⋂ i, {w | 0 < w i} := by
        ext w
        simp only [P, positiveOrthant, mem_ofPred_eq, mem_iInter]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply i)
    · have heq : N = ⋂ i, {w | 0 ≤ w i} := by
        ext w
        simp only [N, mem_ofPred_eq, mem_iInter]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (measurable_pi_apply i)
  have hevent : bridgeGridNonnegative ε s ⟨t, hst⟩ = obs ⁻¹' N :=
    bridgeGridNonnegative_eq_preimage ε s ⟨t, hst⟩
  have hobs : Measurable obs := measurable_gridObservations ε s ⟨t, hst⟩
  refine ⟨?_, ?_⟩
  · rw [hevent]
    exact hPN.2.preimage hobs
  let μ := volume.withDensity (fun w => ENNReal.ofReal (W w / g))
  have hlaw : Measure.map obs B = μ := map_gridObservations ε t x s y hst
  -- Each zero coordinate is a Lebesgue null hyperplane and hence is null for the density.
  have hzero : ∀ᵐ w ∂μ, ∀ i, w i ≠ 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => volume) i 0
  have hmass : μ P = μ N := by
    apply measure_congr
    filter_upwards [hzero] with w hw
    apply propext
    exact ⟨fun hp i => (hp i).le, fun hn i => lt_of_le_of_ne (hn i) (hw i).symm⟩
  -- The normalized weight has mass one, which gives integrability of the grid weight.
  have hg : 0 < g := HeatKernel.heat_pos (sub_pos.mpr hst) _
  have hW_nonneg (w) : 0 ≤ W w :=
    Finset.prod_nonneg fun _ _ => HeatKernel.heat_nonneg _ _
  have hmW := measurable_gridHeatWeight ε s ⟨t, hst⟩ y x
  have hnormalized : Integrable (fun w => W w / g) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hmW.div_const g).aestronglyMeasurable
      (ae_of_all _ fun w => div_nonneg (hW_nonneg w) hg.le)).mp
    have htotal : μ univ = 1 := by
      rw [← hlaw, Measure.map_apply hobs MeasurableSet.univ, preimage_univ, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htotal
    rw [htotal]
    exact ENNReal.one_ne_top
  have hI : IntegrableOn W P := by
    have h := hnormalized.mul_const g
    simp only [div_mul_cancel₀ _ hg.ne'] at h
    exact h.integrableOn
  refine ⟨hI, ?_⟩
  -- Evaluate the positive orthant mass and replace it by the nonnegative event mass.
  have hpositive :
      (∫ w in P, W w / g) = (μ P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => div_nonneg (hW_nonneg w) hg.le)
      (hmW.div_const g).aestronglyMeasurable, withDensity_apply _ hPN.1]
  change (∫ w in P, W w) / g = B.real (bridgeGridNonnegative ε s ⟨t, hst⟩)
  rw [← integral_div, hpositive, hmass, ← hlaw, Measure.map_apply hobs hPN.2, ← hevent]
  rfl

end PathLaws.KS

end
