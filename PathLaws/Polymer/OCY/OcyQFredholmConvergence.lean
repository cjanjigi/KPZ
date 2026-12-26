module

public import PathLaws.Polymer.OCY.OcyQEntryConvergence
public import PathLaws.Measure.ComplexFredholmDilation

@[expose] public section

/-! Convergence of the Fredholm determinants on the full scaled BCF rays. -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology

namespace KPZErgodicity.GridTail

/-- BCF `Neilpolyproof`, Step 2, via Astra §2E. The determinants on the
explicitly dilated contour converge, and each equals its admissible original. -/
theorem bcf_q_scaled_fredholm_convergence (N : ℕ) (τ u : PositiveTime) :
    ∃ ε₀ > (0 : ℝ),
      ∃ hK : ∀ (ε : {e : PositiveTime // e.1 < ε₀}) r r',
        Integrable (bcfQScaledIntegrand N τ u ε.1 r r'),
      ∃ hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'),
      ∃ hF : ∀ ε, FredholmSeries volume (bcfQScaledKernel N τ u ε.1 (hK ε)),
      ∃ hFC : FredholmSeries volume (bcfOcyKernel N τ u hC),
        (∀ (ε : {e : PositiveTime // e.1 < ε₀}) (R δ : ℝ → ℝ),
          qLaplaceContourAdmissible (qWhittakerQ ε.1) (qWhittakerQ ε.1).1 R δ →
          ∀ (h : ∀ r r', Integrable (qFredholmIntegrand N (qWhittakerQ ε.1)
            (qWhittakerGamma τ ε.1) (bcfQScaledZeta N τ ε.1 u) (qWhittakerQ ε.1).1 R δ r r'))
            (hF' : FredholmSeries volume (qFredholmKernel N (qWhittakerQ ε.1)
              (qWhittakerGamma τ ε.1) (bcfQScaledZeta N τ ε.1 u) (qWhittakerQ ε.1).1 R δ h)),
          fredholmDet volume (bcfQScaledKernel N τ u ε.1 (hK ε)) (hF ε) =
            fredholmDet volume (qFredholmKernel N (qWhittakerQ ε.1) (qWhittakerGamma τ ε.1)
              (bcfQScaledZeta N τ ε.1 u) (qWhittakerQ ε.1).1 R δ h) hF') ∧
        Tendsto (fun ε => fredholmDet volume (bcfQScaledKernel N τ u ε.1 (hK ε)) (hF ε))
          (comap (fun ε : {e : PositiveTime // e.1 < ε₀} => ε.1.1) (𝓝[>] (0 : ℝ)))
          (𝓝 (fredholmDet volume (bcfOcyKernel N τ u hC) hFC)) := by
  -- Use one positive threshold for the row estimates and the contour identity.
  obtain ⟨εentry, hεentry, hEntry, hC, g, hg, hmeas, hbound, hlim⟩ :=
    bcf_q_scaled_entry_convergence N τ u
  obtain ⟨_, _, εcontour, hεcontour, hidentify⟩ := bcf_q_scaled_integrand_data N τ u
  let ε₀ := min εentry εcontour
  have hε₀ : 0 < ε₀ := lt_min hεentry hεcontour
  let E := {e : PositiveTime // e.1 < ε₀}
  let toEntry (ε : E) : {e : PositiveTime // e.1 < εentry} :=
    ⟨ε.1, ε.2.trans_le (min_le_left _ _)⟩
  let l := comap (fun ε : E => ε.1.1) (𝓝[>] (0 : ℝ))
  have hK (ε : E) (r r' : ℝ) : Integrable (bcfQScaledIntegrand N τ u ε.1 r r') :=
    hEntry (toEntry ε) r r'
  -- The real values of the subtype contain a right neighborhood of zero.
  -- Pullback also preserves countable generation of the one-sided real filter.
  have : l.NeBot := by
    apply Filter.NeBot.comap_of_range_mem (inferInstance : (𝓝[>] (0 : ℝ)).NeBot)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₀)]
      with x hx hsmall
    exact ⟨⟨⟨x, hx⟩, hsmall⟩, rfl⟩
  have : l.IsCountablyGenerated := by infer_instance
  -- Restrict the entrywise limit to the common threshold by pulling back the filter.
  have hrestrict : Tendsto toEntry l
      (comap (fun ε : {e : PositiveTime // e.1 < εentry} => ε.1.1) (𝓝[>] (0 : ℝ))) := by
    rw [tendsto_comap_iff]
    exact tendsto_comap
  have hentry (r r' : ℝ) : Tendsto (fun ε : E => bcfQScaledKernel N τ u ε.1 (hK ε) r r')
      l (𝓝 (bcfOcyKernel N τ u hC r r')) :=
    (hlim r r').comp hrestrict
  -- The common row envelope dominates the coefficient integrals and then the series.
  obtain ⟨hF, hFC, hdetlim⟩ := tendsto_fredholm_det_of_row_bound volume l
    (fun ε : E => bcfQScaledKernel N τ u ε.1 (hK ε)) (bcfOcyKernel N τ u hC)
    (fun ε => hmeas (toEntry ε)) (measurable_bcf_ocy_kernel N τ u hC)
    g hg (fun ε => hbound (toEntry ε)) hentry
  refine ⟨ε₀, hε₀, hK, hC, hF, hFC, ?_, hdetlim⟩
  intro ε R δ hadm h hF'
  -- The admissible inner contour gives the original kernel at the dilated coordinates.
  obtain ⟨_, hentries⟩ := hidentify ε.1 (ε.2.trans_le (min_le_right _ _))
  let K := qFredholmKernel N (qWhittakerQ ε.1) (qWhittakerGamma τ ε.1)
    (bcfQScaledZeta N τ ε.1 u) (qWhittakerQ ε.1).1 R δ h
  have hkernel : bcfQScaledKernel N τ u ε.1 (hK ε) =
      fun r r' => (ε.1.1 : ℂ) * K (ε.1.1 * r) (ε.1.1 * r') :=
    funext fun r => funext fun r' => hentries R δ hadm h r r'
  -- Dilation cancels the row factors against the product Lebesgue Jacobian.
  obtain ⟨_, hdilation⟩ := fredholm_det_dilation K ε.1.1 ε.1.2 hF'
  -- Both series witnesses guard the same coefficient formula after the kernel rewrite.
  simpa only [fredholmDet, hkernel] using hdilation

end KPZErgodicity.GridTail
