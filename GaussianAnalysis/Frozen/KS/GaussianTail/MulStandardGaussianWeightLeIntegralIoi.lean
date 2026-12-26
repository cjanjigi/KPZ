-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import GaussianAnalysis.Frozen.KS.GaussianTail.StandardGaussianWeight
import GaussianAnalysis.Provider.KS.GaussianTail.MulStandardGaussianWeightLeIntegralIoi

/-! Draft statements for the Gaussian tail estimates cited by Dunlap–Sørensen. -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The lower bound for the standard Gaussian tail integral used in the proof of `eq:m2pC2bd`,
S lines 2417–2421 (Durrett, Theorem 1.2.6). -/
theorem mul_standardGaussianWeight_le_integral_Ioi (z : ℝ) (hz : 0 < z) :
    IntegrableOn standardGaussianWeight (Set.Ioi z) ∧
      (z⁻¹ - (z ^ 3)⁻¹) * standardGaussianWeight z ≤
        (∫ u in Set.Ioi z, standardGaussianWeight u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.mul_standardGaussianWeight_le_integral_Ioi_provider z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
