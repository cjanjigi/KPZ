-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.State.QuotientReadouts
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import PathLaws.Frozen.KS.Spaces.Y0Borel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw

public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedProfile
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedWeightedV

import PathLaws.Provider.KS.VShapeLimits.EvolutionDecomposition

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S `thm:whatcanyouconvergeto`, proof using `eq:VAid` and `prop:Vsolves`. The physical
evolution of a V-shaped profile is the mixture of the evolved decomposition.
Proof outline: combine the decomposition identity with linearity of the SHE
convolution, including the equal-time case. -/
theorem evolution_decomposition (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ))
    (z : GreensCDRP.NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (s t : ℝ) (hst : s ≤ t) :
    H (f.1, ⟨(s, t), hst⟩) =
      let p := evolvedPair H (decomposition θ f).1 s t hst
      mixingV p.1 p.2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.evolution_decomposition_provider θ f z H hH s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
