module

public import GreensCDRP.Frozen.SharpEstimates.NormalizedGreenMomentEnvelope
public import GreensCDRP.Frozen.SharpEstimates.FixedTemperaturePowerSup
public import GreensCDRP.Frozen.SharpEstimates.TemperatureWindowPowerSup
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Continuity.RnSupMoments
import GreensCDRP.Continuity.RnFieldIsotropicFixedMoments
import GreensCDRP.Continuity.Sharp.FixedInverseMoments
import GreensCDRP.Continuity.Sharp.FixedSupAnchor
import Mathlib.Tactic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The supremum and reciprocal supremum bounds, retaining the diagonal contribution
separately at fixed temperature (`cor:growth`(i)–(ii), E3). -/
theorem normalizedGreenField_sup_and_reciprocal_sup_moments_le_v2_provider :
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
by
  obtain ⟨p₁, _, hjoint⟩ := isRnField_sup_moment_le.{u}
  refine ⟨max p₁ 71, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro p hp
  have hp1 : 1 ≤ p := le_trans (by norm_num) ((le_max_right _ _).trans hp)
  have hp70 : 70 < p := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h5p : 5 / p < 1 / 14 := by rw [div_lt_iff₀ hp0]; linarith
  have h5p0 : 0 < 5 / p := by positivity
  let σ : ℝ := (1 / 14 - 5 / p) / 2
  have hσ : σ ∈ Set.Ioo 0 (1 / 14 - 5 / p) := ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  have hσ₂ : σ ≤ 1 / 2 := by dsimp [σ]; linarith
  obtain ⟨Cj, hCj, hJ⟩ := hjoint p ((le_max_left _ _).trans hp)
  obtain ⟨Cf, hCf, hF⟩ := Continuity.fixed_moment_le.{u} p σ hp70 hσ
  obtain ⟨Ci, hCi, hI⟩ := Continuity.fixed_inv_sharp_moment_le.{u} p σ hp70 hσ
  let C : ℝ := Cj + 2 ^ (p - 1) + 2 ^ (p - 1) * 4 ^ p * (Cf + Ci)
  have hjC : Cj ≤ C := by
    dsimp [C]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have haC : (2 : ℝ) ^ (p - 1) ≤ C := by
    have h : 0 ≤ (2 : ℝ) ^ (p - 1) * 4 ^ p * (Cf + Ci) := by positivity
    dsimp [C]; linarith
  have hcoef (c : ℝ) (hc : c ≤ Cf + Ci) :
      (2 : ℝ) ^ (p - 1) * 4 ^ p * c ≤ C := by
    have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1) * 4 ^ p)
    dsimp [C]; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1)]
  refine ⟨C, hCj.trans_le hjC, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB T' K' B' H
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  have hdiag (β : ℝ) : ∀ᵐ ω ∂P, normalizedGreen (Z ω) β 0 0 0 0 le_rfl = 1 := by
    obtain ⟨-, I, -, hI⟩ := hZ
    exact (hI 0 0 0 0 β le_rfl).2.1 rfl
  have hweight {z a : ℝ} (hz : 0 < z) (ha : a < 0) :
      momentWeight a z = ENNReal.ofReal |z| ^ a := by
    rw [momentWeight_of_neg ha, abs_of_pos hz]
  have hinv {z : ℝ} (hz : 0 < z) : ENNReal.ofReal |z| ^ (-p) = ENNReal.ofReal |z⁻¹| ^ p := by
    rw [ENNReal.rpow_neg, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.2 hz.ne'), ENNReal.inv_rpow]
  have hjoint_coef (U V Y : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hY : 0 ≤ Y) :
      Cj * Real.exp (Cj * U * V) * Y ≤ C * Real.exp (C * U * V) * Y := by
    have he := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjC hU) hV)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hjC he (Real.exp_pos _).le (hCj.le.trans hjC)) hY
  have hfixed_coef (c β : ℝ) (hc : c ≤ Cf + Ci) :
      ENNReal.ofReal ((2 ^ (p - 1) * 4 ^ p * c) * |β| ^ p * (T * K) ^ (3 * p)) ≤
        ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcoef c hc) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (by positivity) _))
  obtain ⟨hJp, hJn, -⟩ := hJ Ω P W hW Z hZ T K B hT hK hB
  -- The two joint-window displays use the existing joint bounds.
  refine ⟨?_, ?_, fun β => ⟨?_, ?_⟩⟩
  · change (∫⁻ ω, (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        momentWeight p (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))) ∂P) ≤ _ at hJp
    simp only [momentWeight_of_pos hp0] at hJp
    exact hJp.trans (ENNReal.ofReal_le_ofReal (hjoint_coef _ _ _ (by positivity)
      (by positivity) (by positivity)))
  · have hread : ∀ᵐ ω ∂P, temperatureWindowPowerSup (Z ω) (-p) T' K' B' =
        ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
          momentWeight (-p) (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) := by
      filter_upwards [hpos] with ω hω
      exact iSup_congr fun q => (hweight (hω _ _ _ _ _ q.2.1.1) (neg_neg_of_pos hp0)).symm
    rw [lintegral_congr_ae hread]
    exact hJn.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (hjoint_coef _ _ _ (by positivity) (by positivity) (by positivity))) le_rfl)
  -- At fixed temperature, the positive and reciprocal fields both have unit anchor.
  · have h := Continuity.integrate_fixed_box_anchor P hT.le hK.le hσ.1 hσ₂ hp1 hCf.le
        (fun ω a => Z ω (⟨a.1, a.2.1⟩, β))
        ((hdiag β).mono fun ω hω _ => hω) (hF Ω P W hW Z hZ T K β hT hK)
    exact h.trans (add_le_add (ENNReal.ofReal_le_ofReal haC)
      (mul_le_mul' (hfixed_coef Cf β (by linarith)) le_rfl))
  · have hread : ∀ᵐ ω ∂P, fixedTemperaturePowerSup (Z ω) (-p) T' K' β =
        ⨆ q : ↥(timeSpaceBox T K), ENNReal.ofReal |(Z ω (⟨q.1, q.2.1⟩, β))⁻¹| ^ p := by
      filter_upwards [hpos] with ω hω
      exact iSup_congr fun q => hinv (hω _ _ _ _ β q.2.1)
    let D8 := normalizedGreenMomentEnvelope P hW Z hZ (-8 * p) H β ^ (1 / 4 : ℝ)
    let D2 := normalizedGreenMomentEnvelope P hW Z hZ (2 * p) H β ^ (3 / 2 : ℝ)
    have hIβ := hI Ω P W hW Z hZ T K β hT hK
    change _ ≤ ENNReal.ofReal (Ci * |β| ^ p * (T * K) ^ (5 * p / 2)) * D8 * D2 at hIβ
    rw [mul_assoc _ D8 D2] at hIβ
    have h := Continuity.integrate_fixed_box_anchor P hT.le hK.le hσ.1 hσ₂ hp1 hCi.le
      (fun ω a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹)
      ((hdiag β).mono fun ω hω _ => by
        change (normalizedGreen (Z ω) β 0 0 0 0 le_rfl)⁻¹ = 1
        rw [hω, inv_one]) hIβ
    rw [lintegral_congr_ae hread]
    refine h.trans (add_le_add (ENNReal.ofReal_le_ofReal haC) ?_)
    change _ ≤ ENNReal.ofReal (C * |β| ^ p * (T * K) ^ (3 * p)) * D8 * D2
    rw [mul_assoc _ D8 D2]
    exact mul_le_mul' (hfixed_coef Ci β (by linarith)) le_rfl

end GreensCDRP
end
