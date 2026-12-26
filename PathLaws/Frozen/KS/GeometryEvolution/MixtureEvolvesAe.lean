-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.Mixing.MixingV
import PathLaws.Provider.KS.GeometryEvolution.MixtureEvolvesAe

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- The mixture of two KPZ solutions driven by the shared noise evolves from the
mixture of their initial heights. Dunlap–Sørensen, Proposition 2.2,
`prop:Vsolves` (lines 918–928), with the domain of `V` corrected by KS-E10.

Exponentiate the mixture, then use the sum of the two integrable
convolutions with the same Green function. Positivity permits taking the logarithm.
On the time diagonal use the initial value. -/
theorem mixture_evolves_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (s : ℝ) (p : ↥ckpz × ↥ckpz) (t : ℝ) (hst : s ≤ t),
        let H := physicalEvolution (Z ω) hz
        mixingV (H (p.1, ⟨(s, t), hst⟩)) (H (p.2, ⟨(s, t), hst⟩)) =
          H (mixingV p.1 p.2, ⟨(s, t), hst⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GeometryEvolution.mixture_evolves_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GeometryEvolution

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
