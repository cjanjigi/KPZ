module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Provider.KS.TiltedShockLaw.InverseCoordinateAverageAux
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import PathLaws.Frozen.KS.Spaces.Y0Borel
import PathLaws.Frozen.KS.Spaces.MemPinnedIff
import PathLaws.Frozen.KS.QueueLaw.MeasurableQueueD
import PathLaws.Frozen.KS.TiltedShockLaw.QueueGapLogRatio
import PathLaws.Frozen.KS.TiltedShockLaw.QueueGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Map
import PathLaws.Frozen.KS.TiltedShockLaw.GapInverseEqIff
import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaGapDerivativeMean
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableShockCenterAtGap
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private theorem queueD_injective (θ : Ioi (0 : ℝ)) : Function.Injective (queueD θ) := by
  intro f g h
  have hfirst : f.1.1 = g.1.1 := congrArg (fun p : X0 θ => p.1.1) h
  have hgap : gap (queueD θ f).1.1 (queueD θ f).1.2 =
      gap (queueD θ g).1.1 (queueD θ g).1.2 := by rw [h]
  -- The output gradient fixes every reanchored weight, including the one at zero.
  have hweight (x : ℝ) : reanchoredWeight f x = reanchoredWeight g x := by
    have hf := ((queue_gap_derivative θ f).2 x).2.2
    rw [hgap] at hf
    exact inv_injective (hf.unique ((queue_gap_derivative θ g).2 x).2.2)
  have hreanchor (a : Y0 θ) (x : ℝ) : reanchoredWeight a x =
      Real.exp (a.1.1.1 x - a.1.2.1 x) * cumulativeWeight a x := by
    change queueIntegral unitTemperature (queueInput a) x = _
    rw [queueIntegral_eq_weightIntegral]
    change Real.exp (1 * (a.1.1.1 x - a.1.2.1 x)) * cumulativeWeight a x = _
    rw [one_mul]
  have hzero (a : Y0 θ) : reanchoredWeight a 0 = cumulativeWeight a 0 := by
    rw [hreanchor, (mem_pinned_iff _).mp a.2.2.1, (mem_pinned_iff _).mp a.2.2.2,
      sub_self, Real.exp_zero, one_mul]
  have hA0 := hweight 0
  rw [hzero f, hzero g] at hA0
  have hpos (a : Y0 θ) (x : ℝ) : 0 < cumulativeWeight a x :=
    ((queue_gap_log_ratio θ a).1 x).2
  -- The log-ratio formula recovers the remaining cumulative weights with that normalization.
  have hA (x : ℝ) : cumulativeWeight f x = cumulativeWeight g x := by
    have hx := congrFun hgap x
    rw [(queue_gap_log_ratio θ f).2 x, (queue_gap_log_ratio θ g).2 x] at hx
    have he := congrArg Real.exp hx
    rw [Real.exp_log (div_pos (hpos f x) (hpos f 0)),
      Real.exp_log (div_pos (hpos g x) (hpos g 0)), hA0] at he
    exact (div_left_inj' (hpos g 0).ne').mp he
  -- Cancel the common positive cumulative weight to read back the other input path.
  apply Subtype.ext
  refine Prod.ext hfirst (Subtype.ext (funext fun x => ?_))
  have hx := hweight x
  rw [hreanchor f, hreanchor g, hA x, hfirst] at hx
  exact (sub_right_inj.mp (Real.exp_injective ((mul_left_inj' (hpos g x).ne').mp hx)))

private theorem ae_queue_gap_derivative (θ : Ioi (0 : ℝ)) :
    ∀ᵐ p ∂nuThetaOnX0 θ, ContDiff ℝ 1 (gap p.1.1 p.1.2) ∧
      ∀ z, 0 < gapDerivative p.1.1 p.1.2 z := by
  -- The injective Borel queue has Borel range, which has full mass by the queue law.
  let : StandardBorelSpace (Y0 θ) := (Y0_borel θ).standardBorel
  have he := X0_toHeightPair_embedding θ
  have hq : MeasurableEmbedding (X0.toHeightPair ∘ queueD θ) :=
    (he.measurable.comp (measurable_queueD θ)).measurableEmbedding
      (he.injective.comp (queueD_injective θ))
  have hRange : MeasurableSet (range (queueD θ)) := by
    apply he.measurableSet_image.mp
    rw [← range_comp]
    exact hq.measurableSet_range
  have hmap : nuThetaOnX0 θ = (queueBrownianInput θ).map (queueD θ) := by
    rw [nuThetaOnX0, nuTheta, ← Measure.map_map he.measurable (measurable_queueD θ),
      he.comap_map]
  have hfull : ∀ᵐ p ∂nuThetaOnX0 θ, p ∈ range (queueD θ) := by
    rw [hmap]
    exact ae_map_mem_range hRange (measurable_queueD θ).aemeasurable
  filter_upwards [hfull] with p hp
  obtain ⟨f, rfl⟩ := hp
  have h := queue_gap_derivative θ f
  refine ⟨h.1, fun z => ?_⟩
  rw [((h.2 z).2.2).deriv]
  exact inv_pos.mpr (h.2 z).2.1

private theorem gapDerivative_spatialCenter (θ : Ioi (0 : ℝ)) (p : X0 θ) (z : ℝ) :
    let q := spatialCenterOnX0 θ z p
    gapDerivative q.1.1 q.1.2 0 = gapDerivative p.1.1 p.1.2 z := by
  -- Reanchoring translates the gap and subtracts its value at the new origin.
  have h : gap (spatialCenterOnX0 θ z p).1.1 (spatialCenterOnX0 θ z p).1.2 =
      fun x => gap p.1.1 p.1.2 (z + x) - gap p.1.1 p.1.2 z := by
    funext x
    simp only [gap, spatialCenterOnX0, spatialCenterPair, spatialCenterHeight, spatialCenter]
    ring
  change deriv (gap (spatialCenterOnX0 θ z p).1.1 (spatialCenterOnX0 θ z p).1.2) 0 = _
  rw [h, deriv_sub_const, deriv_comp_const_add, add_zero]

private theorem gapInverse_ratio (θ : Ioi (0 : ℝ)) (p : X0 θ) :
    Tendsto (fun L : ℝ => gapInverse p L / L) atTop (𝓝 (1 / (2 * θ.1))) := by
  have hm : Tendsto (fun x : ℝ => p.1.1.1 x / x) atTop (𝓝 (-θ.1)) := p.2.1.1.1
  have hp : Tendsto (fun x : ℝ => p.1.2.1 x / x) atTop (𝓝 θ.1) := p.2.1.1.2.2.1
  -- The two right slopes give the gap slope. Evaluate it along the inverse and reciprocate.
  have hd : Tendsto (fun x => gap p.1.1 p.1.2 x / x) atTop (𝓝 (2 * θ.1)) := by
    simpa only [gap, sub_div, sub_neg_eq_add, two_mul] using hp.sub hm
  have h := (hd.comp (gapInverse p).tendsto_atTop).inv₀ (mul_pos two_pos θ.2).ne'
  rw [← one_div] at h
  refine h.congr fun L => ?_
  simp only [Function.comp_apply, (gapInverse_eq_iff p L (gapInverse p L)).mp rfl,
    inv_div]

private theorem interval_average_substitution (d g : ℝ → ℝ) (b L : ℝ)
    (hb : 0 < b) (hL : 0 < L) (h0 : d 0 = 0) (h1 : d b = L)
    (hd : ContDiff ℝ 1 d) (hdpos : ∀ z, 0 < deriv d z)
    (hg : IntegrableOn g (Icc 0 L)) :
    let k := fun z => (g ∘ d) z * deriv d z
    IntegrableOn k (Icc 0 b) ∧ (⨍ ζ in 0..L, g ζ) = (b / L) * (⨍ z in 0..b, k z) := by
  let k := fun z => (g ∘ d) z * deriv d z
  change IntegrableOn k (Icc 0 b) ∧ (⨍ ζ in 0..L, g ζ) = (b / L) * (⨍ z in 0..b, k z)
  have hderiv (z : ℝ) : HasDerivAt d (deriv d z) z :=
    ((hd.differentiable one_ne_zero) z).hasDerivAt
  have hg' : IntervalIntegrable g volume (d 0) (d b) := by
    rw [h0, h1]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le (by finiteness)).mpr hg
  -- Substitute ζ = d(z) in the Borel integral and keep the Jacobian.
  have hk' : IntervalIntegrable k volume 0 b :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (a := 0) (b := b) (f := d) (f' := deriv d) (g := g)
      hd.continuous.continuousOn (fun z _ => hderiv z) (fun z _ => (hdpos z).le)).mpr hg'
  have hchange : (∫ z in 0..b, k z) = ∫ ζ in 0..L, g ζ := by
    have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := b) (f := d) (f' := deriv d) (g := g)
      hd.continuous.continuousOn (fun z _ => hderiv z) (fun z _ => (hdpos z).le)
    rwa [h0, h1] at hs
  -- Divide by L and retain b/L in front of the spatial average.
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hb.le (by finiteness)).mp hk', ?_⟩
  rw [interval_average_eq_div, interval_average_eq_div, sub_zero, sub_zero, ← hchange]
  rw [div_mul_div_comm, mul_comm L, mul_div_mul_left _ _ hb.ne']

private theorem gap_substitution (θ : Ioi (0 : ℝ)) (p : X0 θ) (F : X0 θ → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ q, ‖F q‖ ≤ C)
    (hd : ContDiff ℝ 1 (gap p.1.1 p.1.2)) (hdpos : ∀ z, 0 < gapDerivative p.1.1 p.1.2 z)
    (L : ℝ) (hL : 0 < L) :
    let b : ℝ → ℝ := gapInverse p
    let g := fun ζ => F (shockCenterAtGap θ p ζ)
    let k := fun z => F (spatialCenterOnX0 θ z p) * gapDerivative p.1.1 p.1.2 z
    0 < b L ∧ IntegrableOn g (Icc 0 L) ∧ IntegrableOn k (Icc 0 (b L)) ∧
      (⨍ ζ in 0..L, g ζ) = (b L / L) * (⨍ z in 0..b L, k z) := by
  let d := gap p.1.1 p.1.2
  let b := gapInverse p
  let g := fun ζ => F (shockCenterAtGap θ p ζ)
  let k := fun z => F (spatialCenterOnX0 θ z p) * deriv d z
  change 0 < b L ∧ IntegrableOn g (Icc 0 L) ∧ IntegrableOn k (Icc 0 (b L)) ∧
    (⨍ ζ in 0..L, g ζ) = (b L / L) * (⨍ z in 0..b L, k z)
  have hd0 : d 0 = 0 := by
    change p.1.2.1 0 - p.1.1.1 0 = 0
    rw [(mem_pinned_iff _).mp p.2.2.1, (mem_pinned_iff _).mp p.2.2.2, sub_self]
  have hb0 : b 0 = 0 := (gapInverse_eq_iff p 0 0).mpr hd0
  have hb : 0 < b L := hb0 ▸ b.strictMono hL
  have hdb : d (b L) = L := (gapInverse_eq_iff p L (b L)).mp rfl
  let sectionAt (ζ : ℝ) : X0 θ × ℝ := (p, ζ)
  have hsection : Measurable sectionAt := measurable_const.prodMk measurable_id
  have hg : Measurable g := by
    change Measurable (F ∘ ((fun q : X0 θ × ℝ => shockCenterAtGap θ q.1 q.2) ∘ sectionAt))
    exact hF.comp ((measurable_shockCenterAtGap θ).comp hsection)
  have hgi : IntegrableOn g (Icc 0 L) :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top hg.aestronglyMeasurable C
      (Eventually.of_forall fun ζ => hC (shockCenterAtGap θ p ζ))
  -- Undoing the gap level gives the spatially reanchored test.
  have hk : (fun z => (g ∘ d) z * deriv d z) = k := by
    funext z
    change F (spatialCenterOnX0 θ (b (d z)) p) * deriv d z = _
    rw [(gapInverse_eq_iff p (d z) z).mpr rfl]
  have hsubst := interval_average_substitution d g (b L) L hb hL hd0 hdb hd hdpos hgi
  change IntegrableOn (fun z => (g ∘ d) z * deriv d z) (Icc 0 (b L)) ∧
    (⨍ ζ in 0..L, g ζ) = (b L / L) * (⨍ z in 0..b L, (g ∘ d) z * deriv d z) at hsubst
  rw [hk] at hsubst
  exact ⟨hb, hgi, hsubst⟩

/-- The pathwise inverse-coordinate average and its limit in Dunlap–Sørensen,
`eq:dividebyL`, with the bounded Borel test of KS-E16. -/
theorem inverse_coordinate_average_provider (θ : Ioi (0 : ℝ)) (F : X0 θ → ℝ)
    (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    let weighted := fun p : X0 θ => F p * gapDerivative p.1.1 p.1.2 0
    Integrable weighted (nuThetaOnX0 θ) ∧
    ∀ᵐ p ∂nuThetaOnX0 θ,
      let b : ℝ → ℝ := gapInverse p
      let g := fun ζ => F (shockCenterAtGap θ p ζ)
      let k := fun z => F (spatialCenterOnX0 θ z p) * gapDerivative p.1.1 p.1.2 z
      (∀ L : ℝ, 0 < L →
        0 < b L ∧ IntegrableOn g (Icc 0 L) ∧ IntegrableOn k (Icc 0 (b L)) ∧
        (⨍ ζ in 0..L, g ζ) = (b L / L) * (⨍ z in 0..b L, k z)) ∧
      Tendsto (fun L : ℝ => b L / L) atTop (𝓝 (1 / (2 * θ.1))) ∧
      Tendsto (fun L : ℝ => ⨍ ζ in 0..L, g ζ) atTop
        (𝓝 ((1 / (2 * θ.1)) * ∫ p, weighted p ∂nuThetaOnX0 θ)) := by
  let D := fun p : X0 θ => gapDerivative p.1.1 p.1.2 0
  let weighted := fun p : X0 θ => F p * D p
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have hCF (p : X0 θ) : ‖F p‖ ≤ C := hC _ ⟨p, rfl⟩
  -- Pull the Gamma first moment back along the Borel inclusion of the pinned pair.
  let E : X0 θ → HeightState × HeightState := X0.toHeightPair
  have he : MeasurePreserving E (nuThetaOnX0 θ) (nuTheta θ) :=
    ⟨(X0_toHeightPair_embedding θ).measurable, (lawsOnX0_map θ).1⟩
  have hDm : Measurable D := (measurable_gapDerivative 0).comp he.measurable
  have hDi : Integrable D (nuThetaOnX0 θ) :=
    he.integrable_comp_of_integrable (nuTheta_gap_derivative_mean θ 0).1
  have hwi : Integrable weighted (nuThetaOnX0 θ) :=
    hDi.bdd_mul hF.aestronglyMeasurable (Eventually.of_forall hCF)
  refine ⟨hwi, ?_⟩
  filter_upwards [ae_queue_gap_derivative θ,
    spatial_pointwise_average θ weighted (hF.mul hDm) hwi] with p hp hAvg
  -- The pathwise substitution and the right-slope prefactor hold on this event.
  have hsub := gap_substitution θ p F hF C hCF hp.1 hp.2
  have hratio := gapInverse_ratio θ p
  refine ⟨hsub, hratio, ?_⟩
  -- The derivative is covariant under reanchoring, so the Birkhoff test is the Jacobian test.
  have hk (z : ℝ) : weighted (spatialCenterOnX0 θ z p) =
      F (spatialCenterOnX0 θ z p) * gapDerivative p.1.1 p.1.2 z := by
    exact congrArg (F (spatialCenterOnX0 θ z p) * ·) (gapDerivative_spatialCenter θ p z)
  have hSpatial := hAvg.2.comp (gapInverse p).tendsto_atTop
  have hLim := hratio.mul hSpatial
  refine hLim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change gapInverse p L / L *
    (⨍ z in 0..gapInverse p L, weighted (spatialCenterOnX0 θ z p)) = _
  simp_rw [hk]
  exact (hsub L hL).2.2.2.symm

end PathLaws.KS.TiltedShockLawLocal

end
