module

public import KPZErgodicity.Main.Provider.GenericSpeed.DeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadout
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import KPZErgodicity.Main.StationaryPolymerDeviations.OneInfiniteCaseAux

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology NNReal

/-- The time-zero profile marginal in `431` transfers the stationary slopes of
`la-pm` to the generic cocycle on a common full-measure event. -/
theorem stationary_profile_slopes_ae {ν : Measure Gamma} [IsProbabilityMeasure ν]
    {P : Measure State} [IsProbabilityMeasure P]
    (hmap : Measure.map (fun γ => genericProfile γ 0) ν =
      Measure.map (fun f : State => f.1.1) P) :
    ∀ᵐ γ ∂ν, ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
      Tendsto (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atBot (𝓝 lamMinus) ∧
      Tendsto (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atTop (𝓝 lamPlus) := by
  have hfixed {am ap : EReal} (h : is_deterministic_extended_slopes P am ap) :
      ∀ᵐ γ ∂ν,
        Tendsto (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atBot (𝓝 am) ∧
        Tendsto (fun x : ℝ => ((genericCocycle γ 0 0 0 x / x : ℝ) : EReal)) atTop (𝓝 ap) := by
    filter_upwards [one_infinite_slope_limits P ν hmap am ap h] with γ hγ
    constructor
    · have hr : Set.range (Subtype.val : SpatialSlopePoint → ℝ) ∈ (atBot : Filter ℝ) := by
        rw [Subtype.range_coe_subtype]
        exact (eventually_lt_atBot 0).mono fun _ hx => hx.ne
      apply (tendsto_comap'_iff hr).mp
      simpa only [Function.comp_def] using hγ.1
    · have hr : Set.range (Subtype.val : SpatialSlopePoint → ℝ) ∈ (atTop : Filter ℝ) := by
        rw [Subtype.range_coe_subtype]
        exact (eventually_gt_atTop 0).mono fun _ hx => hx.ne'
      apply (tendsto_comap'_iff hr).mp
      simpa only [Function.comp_def] using hγ.2
  -- Uniqueness of both limits makes the event uniform in the specified pair.
  by_cases hex : ∃ am ap, is_deterministic_extended_slopes P am ap
  · obtain ⟨am, ap, hs⟩ := hex
    have hunique (bm bp : EReal) (hb : is_deterministic_extended_slopes P bm bp) :
        bm = am ∧ bp = ap := by
      obtain ⟨_, ha, hb⟩ := ((hfixed hs).and (hfixed hb)).exists
      exact ⟨tendsto_nhds_unique hb.1 ha.1, tendsto_nhds_unique hb.2 ha.2⟩
    filter_upwards [hfixed hs] with γ hγ bm bp hb
    obtain ⟨rfl, rfl⟩ := hunique bm bp hb
    exact hγ
  · exact ae_of_all _ fun _ am ap h => (hex ⟨am, ap, h⟩).elim

/-- The exponential comparison in `fofofo`, or its reflection used in `conf4`,
bounds the stationary slope on the corresponding tail when the threshold
probability is positive. -/
theorem slope_bound_of_exponential_comparison {L : Filter ℝ} [NeBot L]
    {a b : ℝ → ℝ} {lam p : ℝ} {s : EReal}
    (hp : 0 < p)
    (ha : Tendsto (fun x => a x / x) L (𝓝 lam))
    (hb : Tendsto (fun x => ((b x / x : ℝ) : EReal)) L (𝓝 s))
    (hi : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0))
    (hcomp : ∀ᶠ x in L, Real.exp (a x) * p ≤ Real.exp (b x)) :
    ((∀ᶠ x in L, 0 < x) → (lam : EReal) ≤ s) ∧
    ((∀ᶠ x in L, x < 0) → s ≤ (lam : EReal)) := by
  -- Divide the logarithmic comparison according to the sign of the coordinate.
  constructor
  · intro hx
    rw [← hb.liminf_eq]
    apply (slope_comparison (k := Real.log p) ha hi).1
    filter_upwards [hcomp, hx] with x h hx
    exact div_le_div_of_nonneg_right ((exp_mul_le_exp_iff hp).mp h) hx.le
  · intro hx
    rw [← hb.limsup_eq]
    apply (slope_comparison (k := Real.log p) ha hi).2
    filter_upwards [hcomp, hx] with x h hx
    exact div_le_div_of_nonpos_of_le hx.le ((exp_mul_le_exp_iff hp).mp h)


end KPZErgodicity

end
