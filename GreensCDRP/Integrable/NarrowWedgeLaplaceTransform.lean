module

public import GreensCDRP.Integrable.NarrowWedgeLaplaceTransformDefs
public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import KPZErgodicity.Main.Shape.CghOcyUnitTemperature
public import KPZErgodicity.Main.Shape.CghSpatialShift
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import PathLaws.LastPassage.BrownianMelonLaw
public import PathLaws.LastPassage.WeightedAiryFactorizationDefs
public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs

import GreensCDRP.Integrable.NarrowWedgeLaplaceTransformAux

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

universe u

/-- The physical narrow-wedge SHE Laplace test equals the weighted equal-time
Airy determinant by applying the factor exchange to the half-line determinant
in BCF `ThmIntDisAsy`(a). The height normalization uses Duke `MomentMatch`
and EJP `ppn:PropConnection`. This assembly uses `ocy_laplace_tendsto_she`
(KM-PROVE-GT-OCY-SCALING), `ocy_laplace_fredholm` (KM-PROVE-GT-OCY-LAPLACE),
`bcf_ocy_fredholm_limit` (KM-PROVE-GT-OCY-LIMIT), and
`airy_half_line_fredholm_eq_weighted` (KM-PROVE-GT-AIRY-FACTORS). -/
theorem she_laplace_fredholm_of_deps
    (h_ocy_laplace_tendsto_she :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (d S : PositiveTime),
      let f := fun ω => Real.exp (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))
      let N := fun k : ℕ+ => ocyJumpCount k d
      let fₖ := fun (k : ℕ+) (B : InputPaths (N k)) => Real.exp
        (-(bcfArgument d S (N k) : ℝ) * ocyPartition (N k) (bcfTime d (N k)) B)
      Integrable f P ∧
      (∀ k, Integrable (fₖ k) (brownianInputLaw (N k) PathLaws.DL.standardWienerPathLaw)) ∧
      Tendsto (fun k : ℕ+ => ∫ B, fₖ k B ∂(brownianInputLaw (N k)
        PathLaws.DL.standardWienerPathLaw)) atTop (𝓝 (∫ ω, f ω ∂P)))
    (h_ocy_laplace_fredholm : ∀ (N : ℕ) (τ u : PositiveTime),
      let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
      let f := fun B => Real.exp (-u.1 * ocyPartition N τ B)
      ∃ (hK : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'))
        (hF : FredholmSeries volume (bcfOcyKernel N τ u hK)),
        Integrable f P ∧ Complex.ofReal (∫ B, f B ∂P) = fredholmDet volume (bcfOcyKernel N τ u hK) hF)
    (h_bcf_ocy_fredholm_limit : ∀ (d S : PositiveTime),
      let α := bcfAiryScale d
      let b := bcfAiryThreshold d S
      let τ := bcfTime d
      let u := bcfArgument d S
      ∃ (hN : ∀ N r r', Integrable (bcfOcyIntegrand N (τ N) (u N) r r'))
        (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
        (hFN : ∀ N, FredholmSeries volume (bcfOcyKernel N (τ N) (u N) (hN N)))
        (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r')),
        Tendsto (fun N => fredholmDet volume (bcfOcyKernel N (τ N) (u N) (hN N)) (hFN N))
          atTop (𝓝 (fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL)))
    (h_airy_half_line_fredholm_eq_weighted : ∀ (α : PositiveTime) (b : ℝ),
      ∃ (hL : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
        (hFL : FredholmSeries airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r'))
        (hFM : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y)),
        fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL =
          fredholmDet volume (fun x y => -weightedAiryKernel α b x y) hFM)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : PositiveTime) (b : ℝ) :
    let α := bcfAiryScale d
    let S := airyLaplaceArgument d b
    let f := fun ω => Real.exp (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))
    ∃ h : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y),
      Integrable f P ∧
      Complex.ofReal (∫ ω, f ω ∂P) =
        fredholmDet volume (fun x y => -weightedAiryKernel α b x y) h ∧
      ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
        f ω = Real.exp (-Real.exp (α.1 *
          (d.1 ^ (1 / 3 : ℝ) * cghParabolicHeight ⟨Z ω, hz⟩ d 0 / α.1 - b))) := by
  intro α S f
  -- The test of the scaled OCY polymer converges to the physical SHE test.
  obtain ⟨hf, _, hLaplace⟩ := h_ocy_laplace_tendsto_she P W hW Z hZ d S
  have hLaplaceComplex := (Complex.continuous_ofReal.tendsto (∫ ω, f ω ∂P)).comp hLaplace
  -- BCF's choice of S gives the threshold b in the limiting half-line kernel.
  have hThreshold : bcfAiryThreshold d S = b := by
    change -Real.log (Real.exp (-α.1 * b)) / α.1 = b
    rw [Real.log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ α.2.ne']
  have hFredholm := h_bcf_ocy_fredholm_limit d S
  dsimp only at hFredholm
  rw [hThreshold] at hFredholm
  obtain ⟨hN, hL, hFN, hFL, hDetLimit⟩ := hFredholm
  have hSampledDetLimit := hDetLimit.comp (tendsto_ocyJumpCount_atTop d)
  -- At each sampled rank the finite transform gives the same determinant sequence.
  have hHalfLine : Complex.ofReal (∫ ω, f ω ∂P) =
      fredholmDet airyHalfLineVolume (fun r r' => -airyHalfLineKernel α b hL r r') hFL := by
    refine tendsto_nhds_unique_of_forall hLaplaceComplex hSampledDetLimit fun k => ?_
    let N := ocyJumpCount k d
    obtain ⟨hK, hF, _, hFinite⟩ := h_ocy_laplace_fredholm N (bcfTime d N) (bcfArgument d S N)
    -- The integrability and summability witnesses are propositions in both formulas.
    exact hFinite
  -- Exchange the half-line factors to obtain the weighted equal-time kernel.
  obtain ⟨hL', hFL', hFM, hExchange⟩ := h_airy_half_line_fredholm_eq_weighted α b
  refine ⟨hFM, hf, hHalfLine.trans hExchange, ?_⟩
  -- On the positive event the physical test is the Corwin–Ghosal height test.
  exact she_origin_laplace_eq_cgh_height_ae P W hW Z hZ d α b

end KPZErgodicity.GridTail

end
