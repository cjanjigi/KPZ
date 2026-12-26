module

public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenMomentEnvelope
public import GreensCDRP.Frozen.SharpEstimates.FixedTemperatureHolderSeminorm
import GreensCDRP.Continuity.Sharp.HolderFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The fixed-temperature Hölder bound with moment order `4p` and horizon `2T`
(`prop:rncont`(ii), `eq:rnHolder`, E13). -/
theorem normalizedGreenField_holder_moment_le_fixed_inverse_temperature_v2_provider :
    ∀ (p α γ : ℝ) (hp : 56 < p) (hα : α ∈ Set.Ioo 0 (1 / 14 - 4 / p))
      (hγ : γ ∈ Set.Ioo 0 (1 / 2 - 4 / p)), ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
          (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
          (β T K : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K),
          let hLoss : 0 ≤ 4 / p := div_nonneg (by norm_num) (by linarith)
          let α' : Set.Ioc (0 : ℝ) 1 := ⟨α, hα.1, by linarith [hα.2]⟩
          let γ' : Set.Ioc (0 : ℝ) 1 := ⟨γ, hγ.1, by linarith [hγ.2]⟩
          let H : Set.Ici (0 : ℝ) := ⟨2 * T, mul_nonneg zero_le_two (zero_le_one.trans hT)⟩
          (∫⁻ ω, fixedTemperatureHolderSeminorm (Z ω) α' γ'
              ⟨T, zero_lt_one.trans_le hT⟩ ⟨K, zero_lt_one.trans_le hK⟩ β ^ p ∂P) ≤
            ENNReal.ofReal (C * |β| ^ p * T ^ (2 * p) * K ^ p) *
              normalizedGreenMomentEnvelope P hW Z hZ (4 * p) H β ^ (1 / 4 : ℝ) :=
by
  intro p α γ hp hα hγ
  -- Apply the chart estimate at the selected order (E13).
  obtain ⟨C, hC, hbound⟩ := isRnField_holder_fixed_sharp_moment_le.{u} p α γ hp hα hγ
    (4 * p) le_rfl
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ β T K hT hK
  have hp0 : 0 < p := by linarith
  have hq : 0 < 4 * p := by positivity
  have horder : p / (4 * p) = 1 / 4 := by
    field_simp

  have h := hbound Ω P W hW Z hZ β T K hT hK
  -- The positive-order envelope is the absolute moment in the chart estimate.
  dsimp only at h ⊢
  rw [horder] at h
  simpa only [fixedTemperatureHolderSeminorm, normalizedGreenMomentEnvelope,
    momentWeight_of_pos hq, normalizedGreen] using h

end GreensCDRP
end
