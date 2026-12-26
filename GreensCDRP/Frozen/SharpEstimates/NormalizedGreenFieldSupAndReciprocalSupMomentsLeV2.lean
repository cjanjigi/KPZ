-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenMomentEnvelope
public import GreensCDRP.Frozen.SharpEstimates.FixedTemperaturePowerSup
public import GreensCDRP.Frozen.SharpEstimates.TemperatureWindowPowerSup
import GreensCDRP.Frozen.SharpEstimates.Provider.NormalizedGreenFieldSupAndReciprocalSupMomentsLeV2

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The supremum and reciprocal supremum bounds, retaining the diagonal contribution
separately at fixed temperature (`cor:growth`(i)–(ii), E3). -/
theorem normalizedGreenField_sup_and_reciprocal_sup_moments_le_v2 :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
        (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
        (T K B : ℝ) (hT : 1 < T) (hK : 1 < K) (hB : 1 < B),
        let T' : Set.Ioi (0 : ℝ) := ⟨T, zero_lt_one.trans hT⟩
        let K' : Set.Ioi (0 : ℝ) := ⟨K, zero_lt_one.trans hK⟩
        let B' : Set.Ioi (0 : ℝ) := ⟨B, zero_lt_one.trans hB⟩
        let H : Set.Ici (0 : ℝ) := ⟨2 * T, mul_nonneg zero_le_two T'.2.le⟩
        (∫⁻ ω, temperatureWindowPowerSup (Z ω) p T' K' B' ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) ∧
        (∫⁻ ω, temperatureWindowPowerSup (Z ω) (-p) T' K' B' ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) * K ^ (3 * p)) *
            normalizedGreenMomentEnvelope P hW Z hZ (-8 * p) H (2 * B) ^ (1 / 4 : ℝ) ∧
        ∀ β : ℝ,
          (∫⁻ ω, fixedTemperaturePowerSup (Z ω) p T' K' β ∂P) ≤
            ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
              normalizedGreenMomentEnvelope P hW Z hZ p H β ∧
          (∫⁻ ω, fixedTemperaturePowerSup (Z ω) (-p) T' K' β ∂P) ≤
            ENNReal.ofReal C + ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) *
              normalizedGreenMomentEnvelope P hW Z hZ (-8 * p) H β ^ (1 / 4 : ℝ) *
              normalizedGreenMomentEnvelope P hW Z hZ (2 * p) H β ^ (3 / 2 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GreensCDRP.normalizedGreenField_sup_and_reciprocal_sup_moments_le_v2_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
