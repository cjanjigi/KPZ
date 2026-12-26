module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Draft statements for the Gaussian tail estimates cited by Dunlap–Sørensen. -/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The unnormalized Gaussian weight `exp(-u²/2)` in the proof of `eq:m2pC2bd`, S line 2419. -/
noncomputable def standardGaussianWeight (u : ℝ) : ℝ :=
  Real.exp (-(u ^ 2) / 2)

end GaussianAnalysis

end
