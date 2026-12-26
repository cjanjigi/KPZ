-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.BridgeReflection.G
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
import PathLaws.Provider.KS.BridgeReflection.GPlusEqReflection

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The killed heat kernel equals the difference of the free and reflected
densities with the nonnegative-endpoint indicator, as displayed in
`eq:Gepslimit` of Dunlap–Sørensen, lines 1760–1764. -/
theorem GPlus_eq_reflection (t x s y : ℝ) (hst : s < t) :
    GPlus t x s y hst =
      (G ⟨t - s, sub_pos.mpr hst⟩ (x - y) - G ⟨t - s, sub_pos.mpr hst⟩ (x + y)) *
        (if 0 ≤ x ∧ 0 ≤ y then 1 else 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlus_eq_reflection_provider t x s y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

-- FROZEN_ANCHOR_SUFFIX_END
