module

public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

@[expose] public section

namespace GreensCDRP.Continuity

open MeasureTheory
open scoped ENNReal

/-- The unit diagonal anchor estimate on the four-variable box in `cor:growth`(ii). -/
private theorem fixed_box_anchor (T K σ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hσ : 0 < σ)
    (f : ↥(timeSpaceBox T K) → ℝ)
    (h0 : ∀ hm : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ timeSpaceBox T K, f ⟨_, hm⟩ = 1)
    (q : ↥(timeSpaceBox T K)) :
    ENNReal.ofReal |f q| ≤
      1 + ENNReal.ofReal (4 * (T * K) ^ σ) * endpointHolderSeminorm σ σ (timeSpaceBox T K) f := by
  have hmem : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ timeSpaceBox T K :=
    ⟨le_refl (0 : ℝ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set H := endpointHolderSeminorm σ σ (timeSpaceBox T K) f
  set q₀ : ↥(timeSpaceBox T K) := ⟨_, hmem⟩ with hq₀
  have hv0 : f q₀ = 1 := h0 hmem
  have hTM : T ≤ T * K := le_mul_of_one_le_right (by linarith) hK
  have hKM : K ≤ T * K := le_mul_of_one_le_left (by linarith) hT
  have htri : |f q| ≤ 1 + |f q - f q₀| := by
    rw [hv0]
    have := abs_sub_abs_le_abs_sub (f q) 1
    rw [abs_one] at this
    linarith
  have hstep : ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := by
    calc ENNReal.ofReal |f q| ≤ ENNReal.ofReal (1 + |f q - f q₀|) :=
          ENNReal.ofReal_le_ofReal htri
      _ = 1 + ENNReal.ofReal |f q - f q₀| := by
          rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  by_cases hq : q = q₀
  · have : ENNReal.ofReal |f q| ≤ 1 := by rw [hq, hv0, abs_one, ENNReal.ofReal_one]
    exact this.trans le_self_add
  · set D := |q.1.2.2.1 - q₀.1.2.2.1| ^ σ + |q.1.1 - q₀.1.1| ^ σ +
      |q.1.2.2.2 - q₀.1.2.2.2| ^ σ + |q.1.2.1 - q₀.1.2.1| ^ σ
    have hratio : ENNReal.ofReal (|f q - f q₀| / D) ≤ H :=
      le_iSup_of_le q (le_iSup_of_le q₀ (le_iSup_of_le hq le_rfl))
    have hs := abs_le.2 q.2.2.1
    have ht := abs_le.2 q.2.2.2.1
    have hy := abs_le.2 q.2.2.2.2.1
    have hx := abs_le.2 q.2.2.2.2.2
    have hD4 : D ≤ 4 * (T * K) ^ σ := by
      have c1 : |q.1.2.2.1 - q₀.1.2.2.1| ≤ T * K := by
        change |q.1.2.2.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c2 : |q.1.1 - q₀.1.1| ≤ T * K := by
        change |q.1.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c3 : |q.1.2.2.2 - q₀.1.2.2.2| ≤ T * K := by
        change |q.1.2.2.2 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c4 : |q.1.2.1 - q₀.1.2.1| ≤ T * K := by
        change |q.1.2.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have := Real.rpow_le_rpow (abs_nonneg _) c1 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c2 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c3 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c4 hσ.le
      linarith
    have hDpos : 0 < D := by
      have a1 := Real.rpow_nonneg (abs_nonneg (q.1.2.2.1 - q₀.1.2.2.1)) σ
      have a2 := Real.rpow_nonneg (abs_nonneg (q.1.1 - q₀.1.1)) σ
      have a3 := Real.rpow_nonneg (abs_nonneg (q.1.2.2.2 - q₀.1.2.2.2)) σ
      have a4 := Real.rpow_nonneg (abs_nonneg (q.1.2.1 - q₀.1.2.1)) σ
      by_contra hle
      replace hle := not_lt.mp hle
      have e1 : |q.1.2.2.1 - q₀.1.2.2.1| ^ σ = 0 := by linarith
      have e2 : |q.1.1 - q₀.1.1| ^ σ = 0 := by linarith
      have e3 : |q.1.2.2.2 - q₀.1.2.2.2| ^ σ = 0 := by linarith
      have e4 : |q.1.2.1 - q₀.1.2.1| ^ σ = 0 := by linarith
      rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero, sub_eq_zero]
        at e1 e2 e3 e4
      apply hq
      apply Subtype.ext
      obtain ⟨⟨s, y, t, x⟩, hqm⟩ := q
      simp only at e1 e2 e3 e4
      simp only [hq₀, e1.1, e2.1, e3.1, e4.1]
    have hdiff : ENNReal.ofReal |f q - f q₀| ≤ H * ENNReal.ofReal (4 * (T * K) ^ σ) := by
      have e : |f q - f q₀| = |f q - f q₀| / D * D := by field_simp
      rw [e, ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hDpos.le)]
      exact mul_le_mul' hratio (ENNReal.ofReal_le_ofReal hD4)
    calc ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := hstep
      _ ≤ 1 + H * ENNReal.ofReal (4 * (T * K) ^ σ) := add_le_add le_rfl hdiff
      _ = 1 + ENNReal.ofReal (4 * (T * K) ^ σ) * H := by rw [mul_comm]

/-- The fixed-temperature version of the diagonal argument in `cor:growth`(ii) (E3).
The integrated power bound keeps the diagonal contribution `2^(p-1)` separate
from the increment estimate supplied by the Hölder seminorm. -/
theorem integrate_fixed_box_anchor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T K σ p Ci β : ℝ}
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hσ : 0 < σ) (hσ₂ : σ ≤ 1 / 2)
    (hp : 1 ≤ p) (hCi : 0 ≤ Ci)
    (f : Ω → ↥(timeSpaceBox T K) → ℝ)
    (hdiag : ∀ᵐ ω ∂P, ∀ hm : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
      timeSpaceBox T K, f ω ⟨_, hm⟩ = 1)
    {D : ℝ≥0∞}
    (hH : ∫⁻ ω, endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω) ^ p ∂P ≤
      ENNReal.ofReal (Ci * |β| ^ p * (T * K) ^ (5 * p / 2)) * D) :
    (∫⁻ ω, ⨆ q : ↥(timeSpaceBox T K), ENNReal.ofReal |f ω q| ^ p ∂P) ≤
      ENNReal.ofReal (2 ^ (p - 1)) +
        ENNReal.ofReal ((2 ^ (p - 1) * 4 ^ p * Ci) * |β| ^ p * (T * K) ^ (3 * p)) * D := by
  let H := fun ω => endpointHolderSeminorm σ σ (timeSpaceBox T K) (f ω)
  let c : ℝ := 4 * (T * K) ^ σ
  let b : ℝ := Ci * |β| ^ p * (T * K) ^ (5 * p / 2)
  let a : ℝ := 2 ^ (p - 1)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hTK : 1 ≤ T * K := one_le_mul_of_one_le_of_one_le hT hK
  have hTK0 : 0 ≤ T * K := zero_le_one.trans hTK
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
  -- Raise the pointwise anchor bound to p and split the two summands.
  have hpower : ∀ᵐ ω ∂P,
      (⨆ q : ↥(timeSpaceBox T K), ENNReal.ofReal |f ω q| ^ p) ≤
        ENNReal.ofReal a * (1 + ENNReal.ofReal (c ^ p) * H ω ^ p) := by
    filter_upwards [hdiag] with ω hω
    calc
      _ ≤ (1 + ENNReal.ofReal c * H ω) ^ p :=
        iSup_le fun q => ENNReal.rpow_le_rpow
          (fixed_box_anchor T K σ hT hK hσ (f ω) hω q) hp0
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ((1 : ℝ≥0∞) ^ p + (ENNReal.ofReal c * H ω) ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = _ := by
        rw [h2, ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp0,
          ENNReal.ofReal_rpow_of_nonneg hc hp0]
  -- The spatial box factor combines with the seminorm estimate at order p.
  have hbox : (T * K) ^ (σ * p) * (T * K) ^ (5 * p / 2) ≤ (T * K) ^ (3 * p) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hTK)]
    exact Real.rpow_le_rpow_of_exponent_le hTK (by nlinarith)
  have hcoef : a * c ^ p * b ≤ (a * 4 ^ p * Ci) * |β| ^ p * (T * K) ^ (3 * p) := by
    dsimp only [c, b]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hTK0 _),
      ← Real.rpow_mul hTK0]
    calc
      _ = (a * 4 ^ p * Ci) * |β| ^ p * ((T * K) ^ (σ * p) * (T * K) ^ (5 * p / 2)) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbox (by positivity)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal a * (1 + ENNReal.ofReal (c ^ p) * H ω ^ p) ∂P :=
      lintegral_mono_ae hpower
    _ = ENNReal.ofReal a * (1 + ENNReal.ofReal (c ^ p) * ∫⁻ ω, H ω ^ p ∂P) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * (1 + ENNReal.ofReal (c ^ p) * (ENNReal.ofReal b * D)) :=
      mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hH))
    _ = ENNReal.ofReal a + ENNReal.ofReal (a * c ^ p * b) * D := by
      rw [ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg hc p)),
        ENNReal.ofReal_mul ha, mul_add, mul_one]
      ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)

end GreensCDRP.Continuity

end
