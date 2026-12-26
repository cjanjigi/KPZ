module

public import PathLaws.Frozen.KS.BridgeReflection.G
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeEvent
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
import PathLaws.Brownian.Provider.BridgeEndpoints
import PathLaws.Provider.KS.BridgeReflection.HeatMulBridgeNonnegativeSurvivalAux

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace PathLaws.KS

private theorem bridgeNonnegativeEvent_eq_closed {s t : ℝ} (hst : s < t) :
    bridgeNonnegativeEvent s t = {p | ∀ u : Icc s t, 0 ≤ p u} := by
  let U := (Subtype.val : Icc s t → ℝ) ⁻¹' Ioo s t
  -- Interior times are dense in the closed interval.
  have himage : (Subtype.val : Icc s t → ℝ) '' U = Ioo s t := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hr
      exact ⟨⟨r, hr.1.le, hr.2.le⟩, hr, rfl⟩
  have hclosure : closure U = univ := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      himage, closure_Ioo hst.ne]
    exact preimage_eq_univ_iff.mpr (range_subset_iff.mpr fun u => u.2)
  ext p
  change (∀ u : Ioo s t, 0 ≤ p ⟨u, u.2.1.le, u.2.2.le⟩) ↔ ∀ u : Icc s t, 0 ≤ p u
  constructor
  · intro hp u
    have hsub : U ⊆ p ⁻¹' Ici (0 : ℝ) := fun r hr => hp ⟨r, hr⟩
    have hu : u ∈ closure U := by rw [hclosure]; exact mem_univ u
    exact closure_minimal hsub (isClosed_Ici.preimage p.continuous) hu
  · exact fun hp u => hp ⟨u, u.2.1.le, u.2.2.le⟩

private theorem bridge_nonnegative_mass (t s x y : ℝ) (hst : s < t) :
    (bridgeLaw t x s y hst : Measure C(Icc s t, ℝ)).real (bridgeNonnegativeEvent s t) =
      if 0 ≤ x ∧ 0 ≤ y then 1 - Real.exp (-2 * x * y / (t - s)) else 0 := by
  let μ : Measure C(Icc s t, ℝ) := bridgeLaw t x s y hst
  rw [bridgeNonnegativeEvent_eq_closed hst]
  by_cases hp : 0 ≤ x ∧ 0 ≤ y
  · rw [ite_eq_left hp]
    let T : ℝ≥0 := ⟨t - s, (sub_pos.mpr hst).le⟩
    have hT : (0 : ℝ) < T := sub_pos.mpr hst
    let τ : C(Icc (0 : ℝ) (T : ℝ), Icc s t) :=
      ⟨fun r => ⟨s + r.1, by
        constructor
        · linarith only [r.2.1]
        · have hr : r.1 ≤ t - s := r.2.2
          linarith only [hr]⟩, by fun_prop⟩
    let F (p : C(Icc s t, ℝ)) := p.comp τ
    let E : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∀ u, 0 ≤ p u}
    -- The elapsed-time clock maps the closed-interval event in both directions.
    have hpre : F ⁻¹' E = {p | ∀ u, 0 ≤ p u} := by
      ext p
      change (∀ u, 0 ≤ p (τ u)) ↔ ∀ r, 0 ≤ p r
      constructor
      · intro h r
        let u : Icc (0 : ℝ) (T : ℝ) :=
          ⟨r.1 - s, sub_nonneg.mpr r.2.1, sub_le_sub_right r.2.2 s⟩
        have hu : τ u = r := Subtype.ext (by change s + (r.1 - s) = r.1; ring)
        exact hu ▸ h u
      · exact fun h u => h (τ u)
    have hm : MeasurableSet E := by
      apply IsClosed.measurableSet
      simpa only [E, MapsTo, mem_univ, forall_const, mem_Ici] using
        (ContinuousMap.isClosed_setOfPred_mapsTo (isClosed_Ici (a := (0 : ℝ)))
          (univ : Set (Icc (0 : ℝ) (T : ℝ))))
    have hlaw : μ.map F =
        (brownianBridgeLaw hT y x DL.standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      bridge_law_time_translate s t x y hst
    -- Apply the scalar killed-transition formula after conditioning and taking the weak limit.
    change (μ {p | ∀ u, 0 ≤ p u}).toReal = _
    rw [← hpre, ← Measure.map_apply (ContinuousMap.continuous_precomp τ).measurable hm, hlaw]
    have hmass := bridge_weak_survival T hT y x hp.2 hp.1
    change (brownianBridgeLaw hT y x DL.standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)).real E = _
    rw [hmass, show -2 * y * x = -2 * x * y by ring]
    rfl
  · rw [ite_eq_right hp]
    -- A negative endpoint rules out the closed-interval event almost surely.
    have hnull : μ {p | ∀ u, 0 ≤ p u} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [Provider.brownianBridgeLaw_endpoints_ae DL.standardWienerPathLaw
        DL.standardWienerPathLaw_isBrownian hst y x] with p hpins h
      exact hp ⟨hpins.2 ▸ h ⟨t, hst.le, le_rfl⟩, hpins.1 ▸ h ⟨s, le_rfl, hst.le⟩⟩
    change (μ {p | ∀ u, 0 ≤ p u}).toReal = 0
    rw [hnull, ENNReal.toReal_zero]

private theorem heat_mul_reflection_factor {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    GreensCDRP.heat d (x - y) * (1 - Real.exp (-2 * x * y / d)) =
      GreensCDRP.heat d (x - y) - GreensCDRP.heat d (x + y) := by
  -- Multiplying by the exponential factor reflects the endpoint in the Gaussian.
  have hreflect : GreensCDRP.heat d (x - y) * Real.exp (-2 * x * y / d) =
      GreensCDRP.heat d (x + y) := by
    rw [GreensCDRP.HeatKernel.heat_eq_of_pos hd (x - y),
      GreensCDRP.HeatKernel.heat_eq_of_pos hd (x + y), mul_assoc, ← Real.exp_add]
    have hexponent : -((x - y) ^ 2) / (2 * d) + -2 * x * y / d =
        -((x + y) ^ 2) / (2 * d) := by
      field_simp [hd.ne']
      ring
    rw [hexponent]
  rw [mul_sub, mul_one, hreflect]

/-- The free heat kernel times the bridge survival probability equals the
killed heat kernel, the second identity in Dunlap–Sørensen, `eq:Gepslimit`.
The scalar reflection input is `PathLaws.brownian_killedHalfLine_transition_provider`,
transferred to fixed bridge endpoints in `bridge_weak_survival`. -/
theorem heat_mul_bridge_nonnegative_survival_provider (t s x y : ℝ) (hst : s < t) :
    G ⟨t - s, sub_pos.mpr hst⟩ (x - y) *
        (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).real (bridgeNonnegativeEvent s t) =
      GPlus t x s y hst := by
  classical
  have hd : 0 < t - s := sub_pos.mpr hst
  have hhalf : 0 ≤ (t - s) / 2 := (div_pos hd two_pos).le
  -- The variance-two kernel at half the duration has the free kernel's variance.
  have hvariance : 2 * ((t - s) / 2).toNNReal = NNReal.mk (t - s) hd.le := by
    apply Subtype.ext
    change (2 : ℝ) * ↑(((t - s) / 2).toNNReal) = t - s
    rw [Real.coe_toNNReal _ hhalf]
    ring
  rw [bridge_nonnegative_mass, G, GPlus, killedHalfLineDensity, hvariance]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    by_cases hy : 0 ≤ y
    · rw [ite_eq_left ⟨hx.le, hy⟩, Real.coe_toNNReal _ hy,
        ← GreensCDRP.heat_eq_centered_gaussianPDFReal hd,
        ← GreensCDRP.heat_eq_centered_gaussianPDFReal hd]
      exact heat_mul_reflection_factor hd x y
    · rw [ite_eq_right (fun hp => hy hp.2), Real.toNNReal_of_nonpos (le_of_not_ge hy)]
      simp only [NNReal.coe_zero, sub_zero, add_zero, sub_self, mul_zero]
  · rw [indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt hx))]
    by_cases hp : 0 ≤ x ∧ 0 ≤ y
    · have hxzero := le_antisymm (le_of_not_gt hx) hp.1
      rw [ite_eq_left hp, hxzero]
      simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, sub_self]
    · rw [ite_eq_right hp, mul_zero]

end PathLaws.KS
