module

public import PathLaws.Polymer.OCY.OcyAiryContourDeterminantLimit
import PathLaws.LastPassage.WeightedAiryFactorization

@[expose] public section

/-! The OCY Fredholm determinant limit on the half-line. -/

namespace KPZErgodicity.GridTail

open Filter MeasureTheory PathLaws.Polymer.OCY
open scoped Topology

section

/-- BCF `ThmCDRPdets`(a). Apply the half-line factor exchange to the contour limit. -/
theorem bcf_ocy_fredholm_limit_of_deps (d S : PositiveTime) :
    let α := bcfAiryScale d
    let b := bcfAiryThreshold d S
    let τ := bcfTime d
    let u := bcfArgument d S
    ∃ (hN : ∀ N r r', Integrable (bcfOcyIntegrand N (τ N) (u N) r r'))
      (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
      (hFN : ∀ N, FredholmSeries volume (bcfOcyKernel N (τ N) (u N) (hN N)))
      (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r')),
      Tendsto (fun N => fredholmDet volume (bcfOcyKernel N (τ N) (u N) (hN N)) (hFN N))
        atTop (𝓝 (fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL)) := by
  intro α b τ u
  -- BCF `proofCDRP`: the finite determinants tend to the contour determinant.
  obtain ⟨hN, hA, hFN, hFA, hlim⟩ := bcf_ocy_airy_contour_det_tendsto d S
  -- BCF `PFLemKPZreformuation`: exchange factors in the limiting determinant.
  obtain ⟨hC, hL, hFC, hFL, heq⟩ := airy_contour_fredholm_eq_half_line α b
  have hdet : fredholmDet volume (airyCdrpContourKernel α b hA) hFA =
      fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL := by
    exact heq
  exact ⟨hN, hL, hFN, hFL, hdet ▸ hlim⟩

/-- BCF `ThmCDRPdets`(a), in the form used by the SHE transform. -/
theorem bcf_ocy_fredholm_limit (d S : PositiveTime) :
    let α := bcfAiryScale d
    let b := bcfAiryThreshold d S
    let τ := bcfTime d
    let u := bcfArgument d S
    ∃ (hN : ∀ N r r', Integrable (bcfOcyIntegrand N (τ N) (u N) r r'))
      (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
      (hFN : ∀ N, FredholmSeries volume (bcfOcyKernel N (τ N) (u N) (hN N)))
      (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r')),
      Tendsto (fun N => fredholmDet volume (bcfOcyKernel N (τ N) (u N) (hN N)) (hFN N))
        atTop (𝓝 (fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL)) := by
  exact bcf_ocy_fredholm_limit_of_deps d S

end

end KPZErgodicity.GridTail
