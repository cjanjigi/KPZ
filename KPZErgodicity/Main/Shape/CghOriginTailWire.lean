module

public import GreensCDRP.Integrable.NarrowWedgeLaplaceTransform
public import GreensCDRP.Integrable.OcyNarrowWedgeScaling
public import PathLaws.Polymer.OCY.OcyLaplaceFredholm
public import PathLaws.Polymer.OCY.OcyFredholmLimit
public import PathLaws.LastPassage.WeightedAiryFactorization
public import PathLaws.LastPassage.AiryWeightedDeterminant
public import KPZErgodicity.Main.Shape.CghOriginTail

@[expose] public section
open MeasureTheory
namespace KPZErgodicity.GridTail
open PathLaws.Polymer.OCY
universe u

/-- BCF ThmIntDisAsy(a), Duke MomentMatch and EJP ppn:PropConnection give the SHE Laplace transform. -/
theorem she_laplace_fredholm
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
  exact she_laplace_fredholm_of_deps ocy_laplace_tendsto_she ocy_laplace_fredholm
    bcf_ocy_fredholm_limit airy_half_line_fredholm_eq_weighted P W hW Z hZ d b

/-- Duke MainResult and EJP thm:UpTail give the exponential origin tail. -/
theorem cgh_origin_tail
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ d₀ q₀ B b : ℝ, 0 < d₀ ∧ 0 < q₀ ∧ 0 < B ∧ 0 < b ∧
      ∀ (d : PositiveTime) (q : ℝ), d₀ ≤ (d : ℝ) → q₀ ≤ q →
        P {ω | ∃ hz : green_positive (Z ω), q ≤ |cghParabolicHeight ⟨Z ω, hz⟩ d 0|} ≤
          ENNReal.ofReal (B * Real.exp (-b * q)) := by
  exact cgh_origin_tail_of_deps she_laplace_fredholm weighted_airy_trace_bounds
    weighted_airy_trace_rates P W hW Z hZ

end KPZErgodicity.GridTail
end
