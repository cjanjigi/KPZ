module

public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenMomentEnvelope
public import GreensCDRP.Frozen.SharpEstimates.FixedTemperatureGapHolderSeminorm
import GreensCDRP.Continuity.Sharp.HolderFixedGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The gap Hölder bound with moment order `3p/2` and horizon `2T`
(`prop:rncont`(ii), `eq:rnHoldergap`, E13). -/
theorem normalizedGreenField_holder_moment_le_fixed_inverse_temperature_of_pos_time_gap_v2_provider :
    ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Set.Ioo 0 (1 / 4 - 4 / p))
      (hγ : γ ∈ Set.Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
          (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
          (β T K δ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hδ : δ ∈ Set.Ioo 0 1),
          let hLoss : 0 ≤ 4 / p := div_nonneg (by norm_num) (by linarith)
          let α' : Set.Ioc (0 : ℝ) 1 := ⟨α, hα.1, by linarith [hα.2]⟩
          let γ' : Set.Ioc (0 : ℝ) 1 := ⟨γ, hγ.1, by linarith [hγ.2]⟩
          let H : Set.Ici (0 : ℝ) := ⟨2 * T, mul_nonneg zero_le_two (zero_le_one.trans hT)⟩
          (∫⁻ ω, fixedTemperatureGapHolderSeminorm (Z ω) α' γ'
              ⟨T, zero_lt_one.trans_le hT⟩ ⟨K, zero_lt_one.trans_le hK⟩ ⟨δ, hδ.1⟩ β ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p * δ ^ (-3 * p / 2)) *
              normalizedGreenMomentEnvelope P hW Z hZ (3 * p / 2) H β ^ (2 / 3 : ℝ) :=
by
  intro p α γ hp hα hγ
  -- Apply the chart estimate at the selected order (E13).
  obtain ⟨C, hC, hbound⟩ := isRnField_holder_fixed_gap_sharp_moment_le.{u} p α γ hp hα hγ
    (3 / 2 * p) le_rfl
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ β T K δ hT hK hδ
  have hp0 : 0 < p := by linarith
  have hq : 0 < 3 * p / 2 := by positivity
  have horder : (3 / 2 : ℝ) * p = 3 * p / 2 := by
    ring
  have hexp : p / (3 * p / 2) = 2 / 3 := by field_simp
  have h := hbound Ω P W hW Z hZ β T K δ hT hK hδ
  -- The positive-order envelope is the absolute moment in the chart estimate.
  dsimp only at h ⊢
  rw [horder, hexp] at h
  simpa only [fixedTemperatureGapHolderSeminorm, normalizedGreenMomentEnvelope,
    momentWeight_of_pos hq, normalizedGreen] using h

end GreensCDRP
end
