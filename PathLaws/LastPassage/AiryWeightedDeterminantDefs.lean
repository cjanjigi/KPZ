module

public import PathLaws.LastPassage.AirySpectralTimeSymmetries
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- The Fermi weight in BCF `PFeqKPZ`, with `S = exp(-α b)`. -/
def airyFermiWeight (α : PositiveTime) (b x : ℝ) : ℝ :=
  (1 + Real.exp (α.1 * (b - x)))⁻¹

/-- The real symmetric weighted equal-time kernel, using the accepted
`physicalAirySpectralKernel 0` for the Airy kernel in Duke `eq:AiryKernel`. -/
def weightedAiryKernel (α : PositiveTime) (b x y : ℝ) : ℂ :=
  (Real.sqrt (airyFermiWeight α b x) * PathLaws.physicalAirySpectralKernel 0 x y *
    Real.sqrt (airyFermiWeight α b y) : ℝ)

/-- The trace integrand of the weighted Airy kernel in Duke `eq:AiryKernel`. -/
def weightedAiryDiagonal (α : PositiveTime) (b x : ℝ) : ℝ :=
  airyFermiWeight α b x * PathLaws.physicalAirySpectralKernel 0 x x

end
end KPZErgodicity.GridTail
end
