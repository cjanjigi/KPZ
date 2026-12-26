-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import GaussianAnalysis.Frozen.KS.GaussianTail.StandardGaussianWeight
import GaussianAnalysis.Provider.KS.GaussianTail.IntegralIoiStandardGaussianWeightLe

/-! Draft statements for the Gaussian tail estimates cited by Dunlap–Sørensen. -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The upper bound for the standard Gaussian tail integral underlying the application in
`lem:R1moments`, S lines 2613–2616 (Durrett, Theorem 1.2.6). -/
theorem integral_Ioi_standardGaussianWeight_le (z : ℝ) (hz : 0 < z) :
    IntegrableOn standardGaussianWeight (Set.Ioi z) ∧
      (∫ u in Set.Ioi z, standardGaussianWeight u) ≤ z⁻¹ * standardGaussianWeight z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.integral_Ioi_standardGaussianWeight_le_provider z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
