-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCompAe

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The physical KPZ evolution composes across a time cut using the same Green
realization. Dunlap–Sørensen, `eq:KPZ` in `sec:preliminaries` (lines 859–874),
via the Green paper's `prop:IC:semi-group`.

Intersect the physical-evolution event with the event of
`GreensCDRP.Provider.superposition_semigroup` and the positive-kernel event. Apply
the semigroup law at inverse temperature one to the locally finite measure with
density `exp f`. Convert each nonnegative density integral using the integrability
in `is_physical_evolution`. At the cut, exponentiating the height recovers the
positive convolution, which becomes the density for the second leg. Use the
diagonal identity for either endpoint cut. -/
theorem physicalEvolution_comp_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (f : ↥ckpz) (s r t : ℝ) (hsr : s ≤ r) (hrt : r ≤ t),
        let H := physicalEvolution (Z ω) hz
        H (H (f, ⟨(s, r), hsr⟩), ⟨(r, t), hrt⟩) = H (f, ⟨(s, t), hsr.trans hrt⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physicalEvolution_comp_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
