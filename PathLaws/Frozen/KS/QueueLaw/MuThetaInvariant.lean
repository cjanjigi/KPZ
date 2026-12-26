-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.MuTheta
public import PathLaws.Frozen.KS.QueueLaw.IsPhysicalSolutionAtZero
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.QueueLaw.MuThetaInvariant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, Proposition 2.8 (`prop:mu-invariant`, lines 1050–1055).
Noise-independent μ_ρ initial data have law μ_ρ after KPZ evolution and pinning. -/
-- Identify the solution with the physical evolution from F. Apply scalar Brownian
-- stationarity for normalized SHE, then take logs on the pinned slice.
theorem muTheta_invariant (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (F : Ω → HeightState) (h : Ω → Ici (0 : ℝ) → HeightProfile)
    (hh : ∀ᵐ ω ∂P, is_physical_solution_at_zero (Z ω) (F ω).1 (h ω))
    (hF : HasLaw F (muTheta ρ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (0 : EReal) ⊤ (EReal.coe_lt_top 0)) P) :
    ∀ (t : ℝ) (ht : 0 < t),
      HasLaw (fun ω => spatialCenterPinned 0 (h ω ⟨t, ht.le⟩))
        (muTheta ρ) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.muTheta_invariant_provider ρ P W hW Z hZ F h hh hF hIndep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
