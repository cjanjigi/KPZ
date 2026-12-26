module

public import KPZErgodicity.Main.Synchronization.LineRatiosOneEvent
public import KPZErgodicity.Main.Synchronization.GuardedRatioStateConvergence
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamily
public import KPZErgodicity.Frozen.Main.Synchronization.GlobalAttractorBasin
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.Synchronization.SampledPositiveInfinity
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension Filter MeasureTheory
open scoped NNReal Topology

/-- Two guarded line-source ratios at the same point agree by their defining quotient (`is_line_source_ratio`). -/
theorem line_source_ratio_unique (z : GreensCDRP.NormalizedGreenFunction)
    (F : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime)
    (x a b : ℝ) (ha : is_line_source_ratio z F r 0 0 0 x a)
    (hb : is_line_source_ratio z F r 0 0 0 x b) : a = b := by
  obtain ⟨_, _, _, _, ha⟩ := ha
  obtain ⟨_, _, _, _, hb⟩ := hb
  exact ha.trans hb.symm

private theorem positive_finite_integral_of_shifted_she_value
    (z z' : GreensCDRP.NormalizedGreenFunction) (t x : ℝ) (ht : 0 < t)
    (F : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0)
    (p : Profile) (hF : ∀ y : ℝ, (F r y : ℝ) = p.1 y)
    (hgreen : ∀ y : ℝ, GreensCDRP.greenFunction z' 1 0 y t x ht =
      AppendixC.green z r.1 y 0 x hr)
    (v : ℝ) (hv : GreensCDRP.she_solution_value z' 1 0 t x ht (normalize p).1.1 v) :
    AppendixC.positive_finite_integral
        (fun y => AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) Set.univ ∧
    (∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) = p.1 0 * v := by
  obtain ⟨_, _, _, hint, hvpos, _, hvalue⟩ := hv
  have hp : 0 < p.1 0 := p.2.2.1 0
  -- Translate the kernel and undo the normalization in the integrand.
  have hproduct : (fun y => AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) =
      (fun y => p.1 0 * (GreensCDRP.greenFunction z' 1 0 y t x ht * (normalize p).1.1 y)) := by
    funext y
    rw [hF y, hgreen y]
    change AppendixC.green z r.1 y 0 x hr * p.1 y =
      p.1 0 * (AppendixC.green z r.1 y 0 x hr * (p.1 y / p.1 0))
    field_simp
  -- Rescaling preserves integrability and gives a positive integral.
  have hscaled := hint.const_mul (p.1 0)
  have hintegral :
      (∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) = p.1 0 * v := by
    rw [setIntegral_univ, hproduct, integral_const_mul, ← hvalue]
  refine ⟨⟨?_, hintegral ▸ mul_pos hp hvpos⟩, hintegral⟩
  rw [integrableOn_univ, hproduct]
  exact hscaled

/-- In `thm:1f1s.att`, every global basin member at a nonexceptional slope
converges along the sampled pullback times to the state representing either
signed Busemann profile. The family has the profile property from
`exists_stateValuedFamily`. The common event uses `model_line_ratios_one_event`,
and `tendsto_state_of_guarded_line_ratios` gives convergence in the state topology. -/
theorem global_basin_state_convergence
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (_hD : is_she_cocycle M N D)
      (A : HermiteSobolev.HDual → AttractorFamily)
      (_hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)),
    ∀ (T : Set ℝ≥0), T.Countable → ¬ BddAbove T →
      ∀ᵐ ω ∂M.probability, ∀ lam, lam ∉ exceptionalSlopes (B ω) →
        ∀ sig, ∀ g ∈ globalAttractorBasin (fun r ω => M.noiseShift r ω) lam T,
          Tendsto (fun t : T =>
            sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
              (g (M.noiseShift (-(t.1 : ℝ)) ω)))
            (sampledPositiveInfinity T) (𝓝 (A ω lam sig)) := by
  intro M hP hrecall B hB N D hD A hA T hT _hUnbounded
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : Countable T := hT.to_subtype
  -- Take the countable intersection of the fixed-shift events before choosing the basin member.
  have hGreen := ae_all_iff.mpr (fun t : T => green_shift_covariance_provider M (-(t.1 : ℝ)))
  have hPhysical := ae_all_iff.mpr (fun t : T =>
    (M.shiftPreserving (-(t.1 : ℝ))).quasiMeasurePreserving.ae hD.2.2.2.2)
  filter_upwards [model_line_ratios_one_event ι P M hP hrecall B hB, hA, hGreen, hPhysical]
    with ω hLine hAttractor hGreenω hPhysicalω
  intro lam hlam sig g hg
  -- Extend the moving profiles from the sampled source times to an admissible line datum.
  obtain ⟨f, hNormalize, hBasin⟩ := hg
  obtain ⟨F, hF, hSample⟩ := hBasin ω
  obtain ⟨hLimit, K, c, R, hK, hc, _hR, hBound⟩ := hLine lam F hF
  obtain ⟨heq, hLimit⟩ := hLimit hlam
  let r (t : T) : AppendixC.NonpositiveTime :=
    ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩
  let u (t : T) : State :=
    sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω) (g (M.noiseShift (-(t.1 : ℝ)) ω))
  have hDuration : Tendsto (fun t : T => (t.1 : ℝ)) (sampledPositiveInfinity T) atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_comap
  have hSource : Tendsto (fun t => (r t).1) (sampledPositiveInfinity T) atBot :=
    tendsto_neg_atTop_atBot.comp hDuration
  -- The physical cocycle formula applies eventually, since the sampled durations tend to infinity.
  have hRatio : ∀ᶠ t in sampledPositiveInfinity T, ∀ x,
      is_line_source_ratio (M.green ω) F (r t) 0 0 0 x ((u t).1.1 x) := by
    filter_upwards [hDuration.eventually (eventually_ge_atTop (1 : ℝ))] with t ht
    have htpos : (0 : ℝ) < (t.1 : ℝ) := zero_lt_one.trans_le ht
    have hr : (r t).1 < 0 := neg_neg_of_pos htpos
    let ω' := M.noiseShift (-(t.1 : ℝ)) ω
    let p := f ω'
    have hSlice (y : ℝ) : (F (r t) y : ℝ) = p.1 y :=
      congrArg (fun data : SampledInitialDatum T => (data t y : ℝ)) hSample
    obtain ⟨d, hd, hnumer⟩ := hPhysicalω t t.1 htpos (g ω')
    rw [← hNormalize ω'] at hd hnumer
    -- Green covariance identifies the restarted kernel with the kernel from the sampled source time.
    have hTransport (x v : ℝ)
        (hv : GreensCDRP.she_solution_value (M.green ω') 1 0 (t.1 : ℝ) x htpos
          (normalize p).1.1 v) :=
      positive_finite_integral_of_shifted_she_value (M.green ω) (M.green ω')
        (t.1 : ℝ) x htpos F (r t) hr p hSlice (fun y => by
          simpa only [ω', r, AppendixC.green, zero_add, add_neg_cancel] using
            hGreenω t 0 y (t.1 : ℝ) x htpos) v hv
    obtain ⟨hdGuard, hdValue⟩ := hTransport 0 d hd
    intro x
    obtain ⟨n, hn, hu⟩ := hnumer x
    obtain ⟨hnGuard, hnValue⟩ := hTransport x n hn
    -- The numerator and denominator have the same positive normalization factor.
    refine ⟨hr, hr, hnGuard, hdGuard, ?_⟩
    rw [hnValue, hdValue, mul_div_mul_left _ _ (p.2.2.1 0).ne']
    simpa only [u, hNormalize ω'] using hu
  -- At a nonexceptional slope, either sign represents the same line limit.
  have hTarget (x : ℝ) :
      (A ω lam sig).1.1 x = Real.exp (unsignedBusemann (B ω) ⟨lam, heq⟩ ((0, 0), (0, x))) := by
    rw [hAttractor lam sig x]
    change Real.exp (B ω lam sig ((0, 0), (0, x))) =
      Real.exp (B ω lam .minus ((0, 0), (0, x)))
    have hSigns : B ω lam .minus = B ω lam .plus := heq
    cases sig with
    | minus => rfl
    | plus => rw [← hSigns]
  -- Restrict the line limit to the sampled source times and endpoints in a compact spatial set.
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun t x => (u t).1.1 x) (A ω lam sig).1.1
        (sampledPositiveInfinity T) J := by
    obtain ⟨C, hC, hBall⟩ := hJ.isBounded.subset_closedBall_lt (0 : ℝ) 0
    refine Metric.tendstoUniformlyOn_iff.mpr fun eps heps => ?_
    obtain ⟨R', _, hApprox⟩ := hLimit C eps hC heps
    filter_upwards [hSource.eventually (eventually_le_atBot R'), hRatio] with t ht htRatio
    intro x hx
    have hxC : |x| ≤ C := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hBall hx
    have hBox : ((0, 0), (0, x)) ∈ ratioEndpointBox C :=
      ⟨by simpa only [abs_zero] using hC.le, by simpa only [abs_zero] using hC.le,
        by simpa only [abs_zero] using hC.le, hxC⟩
    obtain ⟨v, hv, hNear⟩ := hApprox (r t) ht _ hBox
    have hu := line_source_ratio_unique (M.green ω) F (r t) x _ _ (htRatio x) hv
    simpa only [Real.dist_eq, hTarget x, hu, abs_sub_comm] using hNear
  -- Uniqueness also transfers the spatial majorant, so the guarded state limit applies.
  have hMajorant : ∀ᶠ t in sampledPositiveInfinity T, ∀ x,
      (u t).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hSource.eventually (eventually_le_atBot R), hRatio] with t ht htRatio
    intro x
    obtain ⟨v, hv, hle⟩ := hBound (r t) ht x
    rw [line_source_ratio_unique (M.green ω) F (r t) x _ _ (htRatio x) hv]
    exact hle
  exact tendsto_state_of_guarded_line_ratios (M.green ω) F r (sampledPositiveInfinity T)
    u (A ω lam sig) hRatio hUniform ⟨K, c, hK, hc, hMajorant⟩

end KPZErgodicity

end
