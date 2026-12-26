module

public import PathLaws.Frozen.KS.UnitIntervalSobolev.UnitIntervalAbsSup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PathLaws

private lemma volume_unitInterval : volume unitInterval = 1 := by
  simp [unitInterval, Real.volume_Icc]

/-- A continuous function has integrable absolute real powers on the unit interval. -/
private lemma integrableOn_abs_rpow {p : ℝ} (hp : 0 ≤ p) {g : ℝ → ℝ}
    (hg : ContinuousOn g unitInterval) :
    IntegrableOn (fun y => |g y| ^ p) unitInterval := by
  have hpow : ContinuousOn (fun y => |g y| ^ p) unitInterval := by
    intro y hy
    exact (hg.abs y hy).rpow_const (Or.inr hp)
  exact hpow.integrableOn_Icc

/-- Hölder's inequality against the constant one on the unit interval (KS-MAP-2 §3). -/
private lemma integral_abs_le_rpow_integral {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hg : IntegrableOn g unitInterval)
    (hgp : IntegrableOn (fun y => |g y| ^ p) unitInterval) :
    (∫ y in unitInterval, |g y|) ≤
      (∫ y in unitInterval, |g y| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  -- The absolute power is integrable, so the path belongs to L^p on the interval.
  have hLp : MemLp g (ENNReal.ofReal p) (volume.restrict unitInterval) := by
    apply (integrable_norm_rpow_iff hg.aestronglyMeasurable
      (by simp [hp0]) ENNReal.ofReal_ne_top).mp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using hgp
  -- The constant one has L^q norm one for the restricted Lebesgue measure.
  let : IsProbabilityMeasure (volume.restrict unitInterval) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitInterval]⟩
  have hLq :
      MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal p.conjExponent)
        (volume.restrict unitInterval) := memLp_const 1
  have hvol : (volume.restrict unitInterval).real Set.univ = 1 := probReal_univ
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.one_rpow, integral_const,
    hvol, one_smul] using integral_mul_norm_le_Lp_mul_Lq hpq hLp hLq

/-- The deterministic unit-interval bound underlying the Morrey estimate in the proof of
Dunlap–Sørensen `eq:Sgoesaway`, with the factor from KS-MAP-2 §3. -/
theorem unitInterval_absSup_rpow_le_provider (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f unitInterval) :
    unitIntervalAbsSup f ≠ ⊤ ∧
      IntegrableOn (fun y => |f y| ^ p) unitInterval ∧
      IntegrableOn (fun y => |derivWithin f unitInterval y| ^ p) unitInterval ∧
      (unitIntervalAbsSup f).toReal ^ p ≤ (2 : ℝ) ^ (p - 1) *
        ((∫ y in unitInterval, |f y| ^ p) +
          (∫ y in unitInterval, |derivWithin f unitInterval y| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  -- Both the path and its within-interval derivative are continuous up to the endpoints.
  have hfcont : ContinuousOn f unitInterval := hf.continuousOn
  have hUD : UniqueDiffOn ℝ unitInterval :=
    uniqueDiffOn_Icc zero_lt_one
  have hDcont : ContinuousOn (derivWithin f unitInterval) unitInterval :=
    hf.continuousOn_derivWithin hUD le_rfl
  have hfint : IntegrableOn f unitInterval := hfcont.integrableOn_Icc
  have hDint : IntegrableOn (derivWithin f unitInterval) unitInterval :=
    hDcont.integrableOn_Icc
  have hfpow := integrableOn_abs_rpow hp0.le hfcont
  have hDpow := integrableOn_abs_rpow hp0.le hDcont

  let A : ℝ := ∫ y in unitInterval, |f y| ^ p
  let B : ℝ := ∫ y in unitInterval, |derivWithin f unitInterval y| ^ p
  let A₁ : ℝ := ∫ y in unitInterval, |f y|
  let B₁ : ℝ := ∫ y in unitInterval, |derivWithin f unitInterval y|

  -- Recover each increment from the integral of the within-interval derivative.
  have hdiffOrdered (a b : ℝ) (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
      (hab : a ≤ b) : |f b - f a| ≤ B₁ := by
    have hsub : Set.Icc a b ⊆ unitInterval :=
      fun _ ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have hderiv (t : ℝ) (ht : t ∈ Set.Ioo a b) :
        HasDerivAt f (derivWithin f unitInterval t) t := by
      have htU : t ∈ unitInterval := hsub ⟨ht.1.le, ht.2.le⟩
      have hwithin :=
        (hf.differentiableOn (by norm_num) t htU).hasDerivWithinAt
      -- The interior of [a,b] lies in the interior of [0,1].
      exact hwithin.hasDerivAt (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))
    have hint : IntervalIntegrable (derivWithin f unitInterval) volume a b :=
      (hDcont.mono hsub).intervalIntegrable_of_Icc hab
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hfcont.mono hsub) hderiv hint
    have hIoc : Set.Ioc a b ⊆ unitInterval :=
      fun _ ht => hsub ⟨ht.1.le, ht.2⟩
    -- Take absolute values and enlarge the integral of the nonnegative derivative norm.
    calc
      |f b - f a| = |∫ t in a..b, derivWithin f unitInterval t| := by rw [hFTC]
      _ ≤ ∫ t in a..b, |derivWithin f unitInterval t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ = ∫ t in Set.Ioc a b, |derivWithin f unitInterval t| :=
        intervalIntegral.integral_of_le hab
      _ ≤ B₁ := setIntegral_mono_set hDcont.abs.integrableOn_Icc
        (Filter.Eventually.of_forall fun t => abs_nonneg _) (LE.le.eventuallySubset hIoc)

  -- Average the pointwise estimate over the comparison point y on the unit-mass interval.
  have havg (x : ℝ) (hx : x ∈ unitInterval) : |f x| ≤ A₁ + B₁ := by
    have hpt (y : ℝ) (hy : y ∈ unitInterval) : |f x| ≤ |f y| + B₁ := by
      have hdiff : |f x - f y| ≤ B₁ := by
        rcases le_total y x with hyx | hxy
        · exact hdiffOrdered y x hy hx hyx
        · rw [abs_sub_comm]
          exact hdiffOrdered x y hx hy hxy
      calc
        |f x| = |f x - f y + f y| := by rw [sub_add_cancel]
        _ ≤ |f x - f y| + |f y| := abs_add_le _ _
        _ ≤ |f y| + B₁ := by simpa only [add_comm] using add_le_add_right hdiff |f y|
    have hvol_ne : volume unitInterval ≠ ∞ := by
      rw [volume_unitInterval]
      exact ENNReal.one_ne_top
    have hconst : IntegrableOn (fun _ : ℝ => |f x|) unitInterval :=
      integrableOn_const hvol_ne
    have hconstB : IntegrableOn (fun _ : ℝ => B₁) unitInterval :=
      integrableOn_const hvol_ne
    have hfabs : IntegrableOn (fun y => |f y|) unitInterval := hfcont.abs.integrableOn_Icc
    have hmono := setIntegral_mono_on hconst (hfabs.add hconstB) measurableSet_Icc hpt
    rw [integral_add' hfabs hconstB] at hmono
    have hvol : (volume.restrict unitInterval).real Set.univ = 1 := by
      simp only [Measure.real, Measure.restrict_apply_univ, volume_unitInterval,
        ENNReal.toReal_one]
    simpa only [A₁, integral_const, hvol, one_smul] using hmono

  -- Apply Hölder to the two first moments and convexity to their sum.
  have hAf : A₁ ≤ A ^ (1 / p) := integral_abs_le_rpow_integral hp hfint hfpow
  have hBd : B₁ ≤ B ^ (1 / p) := integral_abs_le_rpow_integral hp hDint hDpow
  have hA0 : 0 ≤ A := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hbound (x : ℝ) (hx : x ∈ unitInterval) :
      |f x| ^ p ≤ (2 : ℝ) ^ (p - 1) * (A + B) := by
    have hsum := (havg x hx).trans (add_le_add hAf hBd)
    calc
      |f x| ^ p ≤ (A ^ (1 / p) + B ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hsum hp0.le
      _ ≤ (2 : ℝ) ^ (p - 1) * ((A ^ (1 / p)) ^ p + (B ^ (1 / p)) ^ p) := by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
          (⟨A ^ (1 / p), Real.rpow_nonneg hA0 _⟩ : ℝ≥0)
          (⟨B ^ (1 / p), Real.rpow_nonneg hB0 _⟩ : ℝ≥0) hp.le
      _ = (2 : ℝ) ^ (p - 1) * (A + B) := by
        rw [one_div, Real.rpow_inv_rpow hA0 hp0.ne', Real.rpow_inv_rpow hB0 hp0.ne']

  -- Compactness gives an attained, finite maximum of the absolute path.
  have hcompact : IsCompact unitInterval := isCompact_Icc
  have hne : unitInterval.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨x₀, hx₀, hx₀max⟩ := hcompact.exists_isMaxOn hne hfcont.abs
  have hsup : unitIntervalAbsSup f = ENNReal.ofReal |f x₀| := by
    rw [unitIntervalAbsSup]
    exact le_antisymm (iSup_le fun x => ENNReal.ofReal_le_ofReal (hx₀max x.2))
      (le_iSup (fun x : unitInterval => ENNReal.ofReal |f x|) ⟨x₀, hx₀⟩)
  refine ⟨hsup ▸ ENNReal.ofReal_ne_top, hfpow, hDpow, ?_⟩
  rw [hsup, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact hbound x₀ hx₀

end PathLaws

end
