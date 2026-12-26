-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
import PathLaws.Provider.KS.LargerBasin.LargerBasinStrictWitness

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Remark 2.12, lines 1132–1135: a pair of one-sided linear profiles
belongs to the larger basin but not to 𝒴(θ).

Proof outline: Check the two signed stationary-data tail bounds, and observe that
the first profile has zero slope at positive infinity. -/
theorem larger_basin_strict_witness (θ : Ioi (0 : ℝ)) :
    ∃ p : HeightProfile × HeightProfile,
      (∀ x : ℝ, p.1.1 x = θ.1 * max (-x) 0) ∧
      (∀ x : ℝ, p.2.1 x = θ.1 * max x 0) ∧
      p ∈ pairAttractionBasin θ ∧ p ∉ Y θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.larger_basin_strict_witness_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
