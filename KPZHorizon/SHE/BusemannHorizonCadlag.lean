module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import PathLaws.Cadlag.PathsAux
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

open MeasureTheory Filter PathLaws.Queues KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- H `itm:SHEBusemontlim` and `cor:SHEBuse=KPZH`, with KH-E55: the
measurable càdlàg realization carries both signed profiles simultaneously. -/
theorem exists_busemann_horizon_readout
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) (β : PositiveTemperature) :
    ∃ V : HermiteSobolev.HDual → HorizonPath,
      @Measurable _ _ (HermiteSobolev.completedSigma P) inferInstance V ∧
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ∀ l x : ℝ,
        (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
        horizonLeftProfile (V ω) l x =
          B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) := by
  classical
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  obtain ⟨E, hEm, hE, hpath⟩ := original_busemann_path_event P W hW Z hZ B hB
  let R (ω : HermiteSobolev.HDual) (l : ℝ) (s : BusemannSign) : C(ℝ, ℝ) :=
    ⟨fun x => B ω (l / β.1) s ((0, 0), (0, β.1 ^ 2 * x)) / β.1,
      ((B ω (l / β.1) s).continuous.comp (by fun_prop)).div_const _⟩
  -- Additivity pins profiles and expresses their increments as cocycle values.
  have hc (ω : HermiteSobolev.HDual) (hω : ω ∈ E) :
      IsCadlag (fun l => R ω l .plus) ∧
        ∀ l, Tendsto (fun l => R ω l .plus) (𝓝[<] l) (𝓝 (R ω l .minus)) := by
    have ha := (hpath ω hω).2.2.1
    have hp : PathLaws.Cadlag.pinned_profiles (fun l => R ω l .plus) := by
      intro l
      have h := ha (l / β.1) .plus 0 0 0 0 0 0
      change B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * 0)) / β.1 = 0
      simp only [mul_zero] at *
      have hz : B ω (l / β.1) .plus ((0, 0), (0, 0)) = 0 := by linarith
      rw [hz, zero_div]
    have hi (l x y : ℝ) : R ω l .plus y - R ω l .plus x =
        B ω (l / β.1) .plus ((0, β.1 ^ 2 * x), (0, β.1 ^ 2 * y)) / β.1 := by
      have h := ha (l / β.1) .plus 0 0 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * y)
      change _ / β.1 - _ / β.1 = _ / β.1
      rw [← sub_div]
      congr 1
      linarith
    have hm : PathLaws.Cadlag.monotone_increments (fun l => R ω l .plus) := by
      intro a b hab x y hxy
      rw [hi, hi]
      apply div_le_div_of_nonneg_right _ β.2.le
      rcases eq_or_lt_of_le hab with rfl | hab
      · exact le_rfl
      rcases eq_or_lt_of_le hxy with rfl | hxy
      · have h₁ := ha (a / β.1) .plus 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * x)
        have h₂ := ha (b / β.1) .plus 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * x) 0 (β.1 ^ 2 * x)
        linarith
      have hs := (hpath ω hω).2.1 0 (β.1 ^ 2 * x) (β.1 ^ 2 * y)
        (a / β.1) (b / β.1) (mul_lt_mul_of_pos_left hxy (sq_pos_of_pos β.2))
        (div_lt_div_of_pos_right hab β.2)
      exact hs.2.1.trans hs.2.2.1
    -- Positive drift rescaling preserves the two one-sided filters.
    have ht (l : ℝ) : Tendsto (fun a : ℝ => a / β.1) (𝓝[<] l) (𝓝[<] (l / β.1)) ∧
        Tendsto (fun a : ℝ => a / β.1) (𝓝[>] l) (𝓝[>] (l / β.1)) := by
      constructor <;> apply tendsto_nhdsWithin_iff.mpr <;>
        refine ⟨(continuous_id.div_const β.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩ <;>
        filter_upwards [self_mem_nhdsWithin] with a ha <;>
        exact div_lt_div_of_pos_right ha β.2
    apply PathLaws.Cadlag.isCadlag_of_pointwise_one_sided_limits_provider _ _ hp hm
    · intro l x
      exact (((hpath ω hω).2.2.2.1 0 0 0 (β.1 ^ 2 * x) (l / β.1) .plus).2.comp (ht l).2).div_const _
    · intro l x
      exact (((hpath ω hω).2.2.2.1 0 0 0 (β.1 ^ 2 * x) (l / β.1) .plus).1.comp (ht l).1).div_const _
  -- Extend by the zero path off the measurable full event.
  let V : HermiteSobolev.HDual → HorizonPath := fun ω =>
    if hω : ω ∈ E then ⟨fun l => R ω l .plus, (hc ω hω).1⟩
    else ⟨fun _ => 0, IsCadlag.const⟩
  refine ⟨V, ?_, ?_⟩
  · apply (PathLaws.Cadlag.measurable_iff_eval_provider V).2
    intro l
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have hb : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (l / β.1) .plus) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le _ (le_iSup_of_le _ le_rfl))
    have hm := ((ContinuousMap.measurable_eval ((0, 0), (0, β.1 ^ 2 * x))).comp
      (hb.comp hB.1)).div_const β.1
    have heq : (fun ω => (V ω).1 l x) =
        E.indicator (fun ω => B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [V, R, hω, Set.indicator]
    change Measurable (fun ω => (V ω).1 l x)
    rw [heq]
    exact hm.indicator hEm
  · have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ω ∈ E :=
      ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
    filter_upwards [hEae] with ω hω
    intro l x
    have hleft : horizonLeftProfile (V ω) l = R ω l .minus := by
      apply tendsto_nhds_unique ((V ω).2.tendsto_nhdsLT_leftLim l)
      simpa only [V, dite_eq_left hω] using (hc ω hω).2 l
    constructor
    · simp [V, R, hω]
    · rw [hleft]
      rfl

end KPZHorizon
end
