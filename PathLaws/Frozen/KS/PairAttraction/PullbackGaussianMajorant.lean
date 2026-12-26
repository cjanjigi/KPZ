-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import PathLaws.Frozen.KS.PairAttraction.PinnedPairEvolution
public import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackDensity
public import PathLaws.Frozen.KS.PairAttraction.PullbackPair
public import PathLaws.Frozen.KS.PairAttraction.ForwardPair
public import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianWeight
public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import PathLaws.Provider.KS.PairAttraction.Instances
import PathLaws.Provider.KS.PairAttraction.PullbackGaussianMajorant

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Proposition 2.11 (`prop:spatially-homog-convergence`), KS-E13.
On one full event the normalized ratios, multiplied by any Gaussian test weight,
have an integrable majorant over the whole line.

Proof outline. Use the JRS ratio bounds through `model_line_ratios_one_event`.
The bracketing Busemann profiles on the two half-lines have linear growth by the
Brownian slope law. Transfer the resulting exponential envelope through
`normalized_pullback_ratio`, then use Gaussian integrability of a linear envelope. -/
theorem pullback_gaussian_majorant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∀ᵐ ω ∂P, ∀ (lam : ℝ) (f : HeightProfile),
      heightStationaryDatum f ∈ AppendixC.initialDataClass lam →
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (a : ℝ) (ha : 0 < a),
          Integrable (fun x : ℝ => pullbackGaussianWeight ⟨a, ha⟩ x * (K * Real.exp (c * |x|))) ∧
          ∀ (r : Iio (0 : ℝ)), r.1 ≤ R → ∀ x : ℝ,
            pullbackGaussianWeight ⟨a, ha⟩ x *
                normalizedPullbackDensity (H ω) f ⟨r.1, r.2.le⟩ r.2 x ≤
              pullbackGaussianWeight ⟨a, ha⟩ x * (K * Real.exp (c * |x|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.pullback_gaussian_majorant_provider P W hW Z hZ H hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
