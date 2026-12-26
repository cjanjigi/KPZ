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
import PathLaws.Provider.KS.PairAttraction.PullbackGaussianMajorantAux
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZInvariance.SettingAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- In S, Proposition 2.11 (`prop:spatially-homog-convergence`), KS-E13, the
normalized pullback ratios have a common exponential bound integrable against
every positive Gaussian weight. -/
theorem pullback_gaussian_majorant_provider {Ω : Type*} [MeasurableSpace Ω]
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
              pullbackGaussianWeight ⟨a, ha⟩ x * (K * Real.exp (c * |x|)) := by
  -- The JRS bounds hold on one event before choosing the slope and profile.
  filter_upwards [line_source_majorant_ae P W hW Z hZ, hH] with ω hLine hEvolution
  intro lam f hf
  obtain ⟨K, c, R, hK, hc, hR, hBound⟩ := hLine lam (heightStationaryDatum f) hf
  have hDensity (r : Iio (0 : ℝ)) (hr : r.1 ≤ R) (x : ℝ) :
      normalizedPullbackDensity (H ω) f ⟨r.1, r.2.le⟩ r.2 x ≤ K * Real.exp (c * |x|) := by
    let s : AppendixC.NonpositiveTime := ⟨r.1, r.2.le⟩
    obtain ⟨v, hv, hLe⟩ := hBound s hr x
    -- The physical evolution supplies the two positive integrable convolutions.
    have hRatio : is_line_source_ratio (Z ω) (heightStationaryDatum f) s 0 0 0 x
        (normalizedPullbackDensity (H ω) f s r.2 x) := by
      obtain ⟨hix, hpx, hex⟩ := hEvolution.2.1 f r.1 0 r.2 x
      obtain ⟨hi0, hp0, he0⟩ := hEvolution.2.1 f r.1 0 r.2 0
      refine ⟨r.2, r.2, ?_, ?_, ?_⟩
      · simpa [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
          AppendixC.stationaryDatum, physicalGreen, s] using And.intro hix hpx
      · simpa [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
          AppendixC.stationaryDatum, physicalGreen, s] using And.intro hi0 hp0
      · -- Centering subtracts the logs, and exponentiation yields the quotient.
        simp only [normalizedPullbackDensity, spatialCenterPinned, spatialCenterHeight,
          spatialCenter, zero_add, s, hex, he0, Real.exp_sub, Real.exp_log hpx,
          Real.exp_log hp0, AppendixC.green, heightStationaryDatum,
          AppendixC.stationaryDatum, physicalGreen, Measure.restrict_univ]
    -- The physical density and the JRS bound concern the same guarded quotient.
    have hEq := line_source_ratio_unique (Z ω) (heightStationaryDatum f) s x _ _ hRatio hv
    exact hEq.trans_le hLe
  refine ⟨K, c, R, hK, hc, hR, fun a ha => ⟨?_, ?_⟩⟩
  · -- The linear bound on the logarithm gives Gaussian integrability of the envelope.
    let g : C(ℝ, ℝ) :=
      ⟨fun x => Real.log K + c * |x|, continuous_const.add (continuous_const.mul continuous_abs)⟩
    have hLinear (x : ℝ) : g x ≤ Real.log K + c * |x| := le_rfl
    have hIntegrable :=
      KPZInvariance.integrable_gaussian_exp_of_linear_envelope g (Real.log K) c hLinear a ha
    simpa only [g, ContinuousMap.coe_mk, pullbackGaussianWeight, Real.exp_add, Real.exp_log hK]
      using hIntegrable
  · -- Multiplication by the Gaussian preserves the bound at every point.
    intro r hr x
    have hWeight : 0 ≤ pullbackGaussianWeight ⟨a, ha⟩ x := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hDensity r hr x) hWeight

end PathLaws.KS

end
