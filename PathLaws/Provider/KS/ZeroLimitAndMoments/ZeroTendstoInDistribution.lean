module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsContinuousIncreasing
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsDeviationEnvelopeValue
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsUniqueZero
import PathLaws.Provider.KS.ZeroLimitAndMoments.ZeroTendstoInDistributionAux

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Lemma 5.1 (`lem:h_to_b`, KS-E33–KS-E35). The scaled zero converges in distribution
to the negative limiting intercept divided by the asymptotic slope. -/
theorem zero_tendstoInDistribution_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (θ : ℝ) (hθ : 0 < θ) (J : Ici (0 : ℝ) → ℝ → Ω → ℝ)
    (hJ : ∀ t x, Measurable (J t x))
    (hContinuous : ∀ t, ∀ᵐ ω ∂P,
      IsContinuousIncreasing (fun x => J t x ω))
    (hSlope : ∀ t, ∀ᵐ ω ∂P,
      hasTwoEndSlopes (2 * θ) (fun x => J t x ω))
    (α : ℝ) (hα : 0 < α) (Y : Ω' → ℝ)
    (hIntercept : TendstoInDistribution
      (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * J ⟨t, t.property.le⟩ 0 ω)
      atTop Y (fun _ => P) P')
    (hEnvelope : ∀ ε ∈ Ioo 0 (2 * θ), ∃ M : Ioi (0 : ℝ) → Ω → ℝ,
      (∀ (t : Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
        IsDeviationEnvelopeValue θ ε (fun x => J ⟨t, t.property.le⟩ x ω) (M t ω)) ∧
      TendstoInMeasure P (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * M t ω) atTop (fun _ => 0)) :
    ∃ b : Ici (0 : ℝ) → Ω → ℝ,
      (∀ t, AEMeasurable (b t) P) ∧
      (∀ t, ∀ᵐ ω ∂P, IsUniqueZero (fun x => J t x ω) (b t ω)) ∧
      TendstoInDistribution
        (fun (t : Ioi (0 : ℝ)) ω => (t : ℝ) ^ (-α) * b ⟨t, t.property.le⟩ ω)
        atTop (fun ω => -Y ω / (2 * θ)) (fun _ => P) P' := by
  -- Choose the measurable zero at every time, including time zero.
  have hslope : 0 < 2 * θ := by positivity
  choose b hbmeas hbzero using fun t =>
    exists_measurable_uniqueZero P hslope (J t) (hJ t) (hContinuous t) (hSlope t)
  refine ⟨b, fun t => (hbmeas t).aemeasurable, hbzero, ?_⟩
  let s (t : Ioi (0 : ℝ)) : ℝ := (t : ℝ) ^ (-α)
  let X (t : Ioi (0 : ℝ)) (ω : Ω) : ℝ := s t * J ⟨t, t.property.le⟩ 0 ω
  let B (t : Ioi (0 : ℝ)) (ω : Ω) : ℝ := s t * b ⟨t, t.property.le⟩ ω
  let Z (ω : Ω') : ℝ := -Y ω / (2 * θ)
  have hs (t : Ioi (0 : ℝ)) : 0 ≤ s t := by
    have hpow : 0 < (t : ℝ) ^ α := by
      simpa only [Real.zero_rpow hα.ne'] using Real.rpow_lt_rpow le_rfl t.property hα
    simpa only [s, Real.rpow_neg t.property.le] using (inv_pos.mpr hpow).le
  have hB (t : Ioi (0 : ℝ)) : AEMeasurable (B t) P :=
    (measurable_const.mul (hbmeas ⟨t, t.property.le⟩)).aemeasurable
  have hZ : AEMeasurable Z P' := by
    -- The limit is a continuous function of the limiting intercept.
    exact (hIntercept.aemeasurable_limit.neg.div_const _)
  -- Fix a sequence of positive tolerances decreasing to zero.
  let ε (k : ℕ) : ℝ := θ / ((k : ℝ) + 1)
  have hε (k : ℕ) : ε k ∈ Ioo 0 (2 * θ) := by
    have hle : ε k ≤ θ := div_le_self hθ.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    exact ⟨by dsimp [ε]; positivity, hle.trans_lt (by linarith only [hθ])⟩
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ((tendsto_const_div_atTop_nhds_zero_nat θ).comp
        (tendsto_add_atTop_nat 1))
  choose M hM hMlim using fun k => hEnvelope (ε k) (hε k)
  let E (k : ℕ) (t : Ioi (0 : ℝ)) (ω : Ω) : ℝ := s t * M k t ω
  have hE (k : ℕ) (t : Ioi (0 : ℝ)) : AEMeasurable (E k t) P :=
    aemeasurable_const.mul (aemeasurable_deviationEnvelopeValue P θ (ε k)
      (J ⟨t, t.property.le⟩) (M k t) (hJ _) ((hContinuous _).mono fun _ h => h.1) (hM k t))
  let lower (k : ℕ) (p : ℝ × ℝ) : ℝ :=
    -p.2 / (2 * θ - ε k) + min (-p.1 / (2 * θ - ε k)) (-p.1 / (2 * θ + ε k))
  let upper (k : ℕ) (p : ℝ × ℝ) : ℝ :=
    p.2 / (2 * θ - ε k) + max (-p.1 / (2 * θ - ε k)) (-p.1 / (2 * θ + ε k))
  -- Multiply the corrected bounds by the nonnegative time scale.
  have hbounds (k : ℕ) (t : Ioi (0 : ℝ)) : ∀ᵐ ω ∂P,
      lower k (X t ω, E k t ω) ≤ B t ω ∧ B t ω ≤ upper k (X t ω, E k t ω) := by
    filter_upwards [hContinuous ⟨t, t.property.le⟩, hbzero ⟨t, t.property.le⟩, hM k t]
      with ω hc hb hMω
    have h := combined_bounds_of_deviationEnvelopeValue hθ (hε k).1 (hε k).2 hMω hc.2 hb.1
    simpa only [B, X, E, lower, upper, mul_add, mul_min_of_nonneg _ _ (hs t),
      mul_max_of_nonneg _ _ (hs t), ← mul_div_assoc, mul_neg] using
        And.intro (mul_le_mul_of_nonneg_left h.1 (hs t)) (mul_le_mul_of_nonneg_left h.2 (hs t))
  -- Slutsky gives the bound laws at each fixed tolerance.
  have hL (k : ℕ) : TendstoInDistribution (fun t ω => lower k (X t ω, E k t ω)) atTop
      (fun ω => lower k (Y ω, 0)) (fun _ => P) P' :=
    hIntercept.continuous_comp_prodMk_of_tendstoInMeasure_const
      (show Continuous (lower k) by dsimp [lower]; fun_prop) (hMlim k) (hE k)
  have hU (k : ℕ) : TendstoInDistribution (fun t ω => upper k (X t ω, E k t ω)) atTop
      (fun ω => upper k (Y ω, 0)) (fun _ => P) P' :=
    hIntercept.continuous_comp_prodMk_of_tendstoInMeasure_const
      (show Continuous (upper k) by dsimp [upper]; fun_prop) (hMlim k) (hE k)
  -- Both limiting denominators approach the positive slope as the tolerance vanishes.
  have hquot (y : ℝ) :
      Tendsto (fun k => -y / (2 * θ - ε k)) atTop (𝓝 (-y / (2 * θ))) ∧
      Tendsto (fun k => -y / (2 * θ + ε k)) atTop (𝓝 (-y / (2 * θ))) := by
    have hm : Tendsto (fun k => 2 * θ - ε k) atTop (𝓝 (2 * θ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hεlim
    have hp : Tendsto (fun k => 2 * θ + ε k) atTop (𝓝 (2 * θ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hεlim
    exact ⟨tendsto_const_nhds.div hm hslope.ne', tendsto_const_nhds.div hp hslope.ne'⟩
  have hL' : TendstoInDistribution (fun k ω => lower k (Y ω, 0)) atTop Z (fun _ => P') P' := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hL k).aemeasurable_limit) hZ
      (ae_of_all _ fun ω => ?_)
    simpa only [Z, lower, neg_zero, zero_div, zero_add, min_self] using
      (hquot (Y ω)).1.min (hquot (Y ω)).2
  have hU' : TendstoInDistribution (fun k ω => upper k (Y ω, 0)) atTop Z (fun _ => P') P' := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hU k).aemeasurable_limit) hZ
      (ae_of_all _ fun ω => ?_)
    simpa only [Z, upper, zero_div, zero_add, max_self] using
      (hquot (Y ω)).1.max (hquot (Y ω)).2
  exact tendstoInDistribution_of_limiting_bounds hB hZ hL hU hbounds hL' hU'

end PathLaws.KS

end
