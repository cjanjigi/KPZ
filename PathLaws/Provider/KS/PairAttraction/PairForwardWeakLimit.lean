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

import PathLaws.Provider.KS.PairAttraction.ForwardPairIdentDistribPullbackPair
import PathLaws.Frozen.KS.PairAttraction.JointStationarity
import PathLaws.Frozen.KS.PairAttraction.PairPullbackLimit
import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianMajorant
import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackRatio
import PathLaws.Frozen.KS.PairAttraction.PinnedPairIdentDistribIffExp
import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib
import PathLaws.Measure.FiniteEvaluationExt
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZHorizon.SHE.NormalizedBoundaryReadout

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- Dunlap–Sørensen Proposition 2.11 (`prop:spatially-homog-convergence`,
`eq:convergetofbar`). The shared past-measurable pullback limit has a law
that attracts the forward laws from every admissible deterministic pair. -/
theorem pair_forward_weak_limit_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    ∃ (F : Ω → HeightState × HeightState) (Q : ProbabilityMeasure (HeightState × HeightState)),
      Measurable[noiseSigma P W ⊥ (0 : EReal) (EReal.bot_lt_coe 0)] F ∧
      HasLaw F Q.1 P ∧
      (∀ᵐ ω ∂P, ∀ p ∈ Y θ, Tendsto (pullbackPair (H ω) p) atTop (𝓝 (F ω))) ∧
      ∀ p ∈ Y θ, ∃ L : Ioi (0 : ℝ) → ProbabilityMeasure (HeightState × HeightState),
        (∀ t, HasLaw (fun ω => forwardPair (H ω) p t) (L t).1 P) ∧
        Tendsto L atTop (𝓝 Q) := by
  -- The pullback limit gives one past-measurable pair on the common event.
  obtain ⟨F, hF, hlim⟩ := pair_pullback_limit θ P W hW Z hZ H hH
  have mF : Measurable F := hF.mono (noiseSigma_le P W hW.1 _ _ _) le_rfl
  let Q : ProbabilityMeasure (HeightState × HeightState) := ⟨P.map F, inferInstance⟩
  refine ⟨F, Q, hF, hasLaw_map mF.aemeasurable, hlim, ?_⟩
  intro p hp
  -- For this start, almost sure convergence gives weak convergence of the pullback laws.
  have hshift t := forwardPair_identDistrib_pullbackPair P W hW Z hZ H hH p t
  let : (atTop : Filter (Ioi (0 : ℝ))).IsCountablyGenerated := by
    rw [atTop_Ioi_eq]
    infer_instance
  have hweak := tendstoInDistribution_of_ae_tendsto
    (fun t => (hshift t).aemeasurable_snd) mF.aemeasurable (hlim.mono fun _ h => h p hp)
  -- Each forward law is the corresponding pullback law, so the limit law is Q.
  refine ⟨fun t => ⟨P.map (fun ω => pullbackPair (H ω) p t), inferInstance⟩, ?_, hweak.tendsto⟩
  exact fun t => ⟨(hshift t).aemeasurable_fst, (hshift t).map_eq⟩

end PathLaws.KS

end
