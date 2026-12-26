-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import GaussianAnalysis.Provider.KS.GaussianTail.MeasureRealAbsGeLeOfHasLawGaussianReal

/-! Draft statements for the Gaussian tail estimates cited by Dunlap–Sørensen. -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The two-sided tail bound for a centered Gaussian of variance `σ²` used in `lem:R1moments`,
S lines 2613–2616, with the variance and exponent corrected by KS-E36. -/
theorem measureReal_abs_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (σ : ℝ≥0) (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 (σ ^ 2)) P) (z : ℝ) (hz : 0 < z) :
    P.real {ω | z ≤ |X ω|} ≤
      Real.sqrt (2 / Real.pi) * ((σ : ℝ) / z) * Real.exp (-(z ^ 2) / (2 * (σ : ℝ) ^ 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.measureReal_abs_ge_le_of_hasLaw_gaussianReal_provider σ hσ hX z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
