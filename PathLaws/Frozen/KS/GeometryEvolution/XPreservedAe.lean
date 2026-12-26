-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.X
import PathLaws.Provider.KS.GeometryEvolution.XPreservedAe

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- KPZ evolution preserves the strictly ordered two-slope space on a common event
for all initial profiles and strictly later times. Dunlap–Sørensen, Proposition 2.3,
`prop:Xpreserved` (lines 931–977).

Transfer the two end slopes from
`GreensCDRP.Provider.kpz_height_preserves_asymptotic_slopes_ae` to the real convolution.
The initial profiles are continuous and hence measurable and bounded on compact sets.
Use positivity and the density integral conversion to match the Green height readout.
For each ordered pair of terminal positions, use the ordered double-integral identity.
Strict total positivity from `GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`
and strict input ordering make both factors of the integrand difference positive at
every ordered source pair. Integrate over that positive-measure half-plane and take
the logarithm of the ratio, which is greater than one. -/
theorem X_preserved_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (s : ℝ) (p : ↥ckpz × ↥ckpz), p ∈ X θ → ∀ (t : ℝ) (hst : s < t),
        let H := physicalEvolution (Z ω) hz
        (H (p.1, ⟨(s, t), hst.le⟩), H (p.2, ⟨(s, t), hst.le⟩)) ∈ X θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GeometryEvolution.X_preserved_ae_provider P W hW Z hZ θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GeometryEvolution

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
