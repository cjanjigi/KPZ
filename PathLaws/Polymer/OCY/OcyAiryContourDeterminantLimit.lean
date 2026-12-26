module

public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import PathLaws.LastPassage.WeightedAiryFactorizationDefs
public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsDefs
import PathLaws.Polymer.OCY.OcyAiryKernelConvergence
import PathLaws.Polymer.OCY.OcyAiryUniformRows
import PathLaws.Polymer.OCY.OcyCriticalPointScaling

@[expose] public section

/-! The Fredholm determinant limit on the pulled-back Airy contour. -/

namespace KPZErgodicity.GridTail

open Filter MeasureTheory PathLaws.Polymer.OCY
open scoped Topology

section

/-- BCF `proofCDRP`. The deformed and rescaled finite determinants converge
to the contour Airy determinant before applying the factor exchange. -/
theorem bcf_ocy_airy_contour_det_tendsto (d S : PositiveTime) :
    let α := bcfAiryScale d
    let b := bcfAiryThreshold d S
    let τ := bcfTime d
    let u := bcfArgument d S
    ∃ (hN : ∀ N r r', Integrable (bcfOcyIntegrand N (τ N) (u N) r r'))
      (hA : ∀ r r', Integrable (airyCdrpContourIntegrand α b r r'))
      (hFN : ∀ N, FredholmSeries volume (bcfOcyKernel N (τ N) (u N) (hN N)))
      (hFA : FredholmSeries volume (airyCdrpContourKernel α b hA)),
      Tendsto (fun N => fredholmDet volume (bcfOcyKernel N (τ N) (u N) (hN N)) (hFN N))
        atTop (𝓝 (fredholmDet volume (airyCdrpContourKernel α b hA) hFA)) := by
  intro α b τ u
  -- Use the same saddle in deformation, entry convergence and the row estimate.
  obtain ⟨θ, hθ, hscale, C, hC, hnormalization⟩ := bcf_critical_point_scaling d S
  have hcritical := hnormalization.mono fun _ h => h.1
  have harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (u N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2 :=
    ⟨C, hC, hnormalization.mono fun _ h => h.2⟩
  let σScale : PositiveTime := ⟨α.1⁻¹, inv_pos.mpr α.2⟩
  -- BCF `eq6.3`: deformation and dilation identify the determinants at every rank.
  choose hSteep hN hF hFN hdet using
    (fun N : ℕ => bcf_ocy_steep_fredholm_identity N (τ N) (u N) (θ N) σScale)
  let K (N : ℕ) := bcfSteepKernel N (τ N) (u N) (θ N) σScale (hSteep N)
  -- BCF `PFPropPtConvKPZ`: the entries converge to those of the integral Airy kernel.
  -- By proof irrelevance, the integrability witnesses in the estimates give the same kernel.
  obtain ⟨_, hA, hAiryMeas, hentry⟩ := bcf_steep_kernel_tendsto d S θ hθ hscale hcritical harg
  let A := airyCdrpContourKernel α b hA
  -- BCF `PFPropBoundKPZ`: the steep rows share one integrable envelope on the tail.
  obtain ⟨_, g, hg, hMeas, hbound⟩ := bcf_steep_kernel_uniform_rows d S θ hθ hscale hcritical harg
  -- The entrywise limit inherits the row bound, so use Airy rows on the finite prefix.
  have hArow (r r' : ℝ) : ‖A r r'‖ ≤ g r :=
    le_of_tendsto (hentry r r').norm (hbound.mono fun _ h => h r r')
  obtain ⟨m, hm⟩ := eventually_atTop.1 hbound
  let K' (N : ℕ) := if m ≤ N then K N else A
  have hK'Meas (N : ℕ) : Measurable (fun p : ℝ × ℝ => K' N p.1 p.2) := by
    by_cases h : m ≤ N
    · simpa only [K', ite_eq_left h] using hMeas N
    · simpa only [K', ite_eq_right h] using hAiryMeas
  have hK'row (N : ℕ) (r r' : ℝ) : ‖K' N r r'‖ ≤ g r := by
    by_cases h : m ≤ N
    · simpa only [K', ite_eq_left h] using hm N h r r'
    · simpa only [K', ite_eq_right h] using hArow r r'
  have hK'entry (r r' : ℝ) : Tendsto (fun N => K' N r r') atTop (𝓝 (A r r')) := by
    apply (hentry r r').congr'
    filter_upwards [eventually_ge_atTop m] with N h
    change K N r r' = K' N r r'
    simp only [K', ite_eq_left h]
  -- The integrated Hadamard bounds justify both the coefficient limits and the sum limit.
  obtain ⟨hF', hFA, hlim⟩ :=
    tendsto_fredholm_det_of_row_bound volume atTop K' A hK'Meas hAiryMeas g hg hK'row hK'entry
  -- On the tail, undo the prefix replacement and use the finite determinant identity.
  have htail : (fun N => fredholmDet volume (K' N) (hF' N)) =ᶠ[atTop]
      (fun N => fredholmDet volume (bcfOcyKernel N (τ N) (u N) (hN N)) (hFN N)) := by
    filter_upwards [eventually_ge_atTop m] with N h
    simpa only [fredholmDet, K', ite_eq_left h, K] using hdet N
  exact ⟨hN, hA, hFN, hFA, hlim.congr' htail⟩

end

end KPZErgodicity.GridTail
