-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightEvolution
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightStationary
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightErgodic
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsBusedriftTuple
public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
import KPZHorizon.Provider.SHE.InvariantHeight.BusedriftInvariantHeightLaw

@[expose] public section

open MeasureTheory PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

/-- H Theorem 1.1, `thm:Busedrift`: the displayed Brownian simplex law
is the unique jointly stationary and time-ergodic pinned KPZ height law in
the printed slope class, and each marginal is Brownian with diffusivity one
and its specified drift. A measurable common-noise evolution is produced
before classifying laws for it. The realization statement applies to every
law of the independent Brownian input tuple, on one event for all coordinates
and spatial arguments. All height laws use the existing pinned-path carrier. -/
-- ERRATUM KH-E1: pin all heights and initialize the whole tuple independently of one future noise.
-- ERRATUM KH-E2: use the joint finite-tuple time ergodicity with the prescribed beta scaling.
theorem busedrift_invariant_height_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (k : ℕ) (_hk : 0 < k)
    (lam : OrderedDrifts k) :
    ∃ S : KpzHeightEvolution Ω lam.1,
      (∀ t : ℝ≥0, Measurable
        (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1) ∧
      ∃ ν : ProbabilityMeasure (HeightSlopeState lam.1),
        is_kpz_height_stationary P lam.1 S ν ∧
        is_kpz_height_ergodic P lam.1 S ν ∧
        (∀ ν' : ProbabilityMeasure (HeightSlopeState lam.1),
          is_kpz_height_stationary P lam.1 S ν' →
          is_kpz_height_ergodic P lam.1 S ν' → ν' = ν) ∧
        is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν) ∧
        (∀ νY : Measure (Fin k → PinnedPath), is_nu lam νY →
          ∃ F : (Fin k → PinnedPath) → HeightSlopeState lam.1, Measurable F ∧
            (∀ᵐ Y ∂νY, is_busedrift_tuple β Y (F Y).1) ∧
            Measure.map F νY = (ν : Measure (HeightSlopeState lam.1))) ∧
        ∀ i : Fin k, PathLaws.is_two_sided_brownian_with_drift
          (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.busedrift_invariant_height_law_provider P W hW Z hZ β k _hk lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
