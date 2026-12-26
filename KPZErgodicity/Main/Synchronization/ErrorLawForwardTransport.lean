module

public import KPZErgodicity.Main.Synchronization.PositiveTimeBorelReadouts
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveInfinity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZErgodicity.Main.Synchronization.GuardedRatioStateConvergence
import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import KPZErgodicity.State.NormalizedProfiles
import GreensCDRP.Chaos.Positivity.Positive

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension Filter HermiteSobolev MeasureTheory
open scoped Topology

local notation "Ω" => HermiteSobolev.HDual

private theorem stationary_line_ratio_of_guarded_values
    (z z' : GreensCDRP.NormalizedGreenFunction) (r : AppendixC.NonpositiveTime)
    (hr : r.1 < 0) (s t : ℝ) (hst : s < t) (g : ℝ → AppendixC.PositiveReal)
    (hgreen : ∀ x y, GreensCDRP.greenFunction z' 1 s y t x hst =
      AppendixC.green z r.1 y 0 x hr)
    (x d n v : ℝ)
    (hd : GreensCDRP.she_solution_value z' 1 s t 0 hst (fun y => (g y : ℝ)) d)
    (hn : GreensCDRP.she_solution_value z' 1 s t x hst (fun y => (g y : ℝ)) n)
    (hv : v = n / d) :
    is_line_source_ratio z (AppendixC.stationaryDatum g) r 0 0 0 x v := by
  -- Translating the kernel preserves integrability and the value of each integral.
  have hIntegral (x a : ℝ)
      (ha : GreensCDRP.she_solution_value z' 1 s t x hst (fun y => (g y : ℝ)) a) :
      AppendixC.positive_finite_integral
          (fun y => AppendixC.green z r.1 y 0 x hr * (g y : ℝ)) Set.univ ∧
        a = ∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (g y : ℝ) := by
    obtain ⟨_, _, _, hint, hpos, _, hvalue⟩ := ha
    simp only [hgreen x] at hint hvalue
    exact ⟨⟨by rwa [integrableOn_univ], by rwa [setIntegral_univ, ← hvalue]⟩,
      by rwa [setIntegral_univ]⟩
  obtain ⟨hdGuard, hdValue⟩ := hIntegral 0 d hd
  obtain ⟨hnGuard, hnValue⟩ := hIntegral x n hn
  exact ⟨hr, hr, hnGuard, hdGuard, hv.trans (congrArg₂ (· / ·) hnValue hdValue)⟩

private theorem backward_borel_states_ae
    {Ω' : Type*} [MeasurableSpace Ω'] (M : SHEModel Ω')
    (lam : ℝ) (g : ℝ → AppendixC.PositiveReal) (hg : g ∈ borelSlopeClass lam)
    (hdata : GreensCDRP.she_initial_data (fun y => (g y : ℝ))) :
    ∀ᵐ ω ∂M.probability, ∀ t : AppendixC.PositiveReal, ∃ v : State,
      ∀ x, is_line_source_ratio (M.green ω) (AppendixC.stationaryDatum g)
        ⟨-(t : ℝ), (neg_neg_of_pos t.2).le⟩ 0 0 0 x (v.1.1 x) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- The common Green event allows all strictly ordered source and target times.
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω' M.probability M.noise M.whiteNoise
    M.green M.rnField, GreensCDRP.isRnField_superposition_readout_ae Ω' M.probability
    M.noise M.whiteNoise M.green M.rnField] with ω hpos hread
  intro t
  let r : AppendixC.NonpositiveTime := ⟨-(t : ℝ), (neg_neg_of_pos t.2).le⟩
  have hr : r.1 < 0 := neg_neg_of_pos t.2
  let ν := volume.withDensity (fun y => ENNReal.ofReal (g y : ℝ))
  obtain ⟨hfinite, hprofile, _⟩ :=
    hread ⟨ν, borelSlopeClass_density_mem_icm lam g hg⟩ r.1 0 1 hr
  let p : Profile := ⟨_, hprofile⟩
  have hvalue (x : ℝ) :
      GreensCDRP.she_solution_value (M.green ω) 1 r.1 0 x hr (fun y => (g y : ℝ))
        (p.1 x) :=
    GreensCDRP.she_solution_value_of_pos_finite (M.green ω) 1 r.1 0 x hr
      (fun y => (g y : ℝ)) hdata (fun y => hpos r.1 y 0 x 1 hr.le) (hfinite x).1.2
  -- Normalize by the guarded value at the origin.
  exact ⟨normalize p, fun x => stationary_line_ratio_of_guarded_values (M.green ω)
    (M.green ω) r hr r.1 0 hr g (fun _ _ => rfl) x (p.1 0) (p.1 x) _
    (hvalue 0) (hvalue x) rfl⟩

/-- In `1f1s-weak` (`cor:1f1s`(a)), a Borel datum at a fixed slope has measurable
positive-time SHE states whose forward distances from the shifted attractor converge in
probability. The cited inputs are `th:La:b` for fixed-slope sign agreement,
`specialW` for the static line datum, and `thm:1f1s.att` for state convergence.
The derivation here constructs backward states in the unshifted Green field for all
positive durations and transports their error probabilities at each fixed duration
using `eq:cov.shift`. -/
theorem error_law_forward_transport
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace Ω := completedSigma P.1
    ∀ (M : SHEModel Ω)
      (_hP : M.probability = completedMeasure P.1)
      (_hrecall : ∀ (h : H) (ω : Ω), M.noise (ι.1 h) ω = evaluation h ω)
      (B : Ω → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (_hD : is_she_cocycle M N D) (lam : ℝ)
      (f : Ω → State)
      (_hf : ∀ᵐ ω ∂M.probability,
        is_attractor_state (B ω) lam .minus (f ω) ∧ is_attractor_state (B ω) lam .plus (f ω))
      (_hfInvariant : is_she_invariant_graph D f),
    ∀ g ∈ borelSlopeClass lam,
      ∃ U : AppendixC.PositiveReal → Ω → State,
        (∀ t, Measurable (U t) ∧
          ∀ᵐ ω ∂M.probability, is_positive_time_borel_she_state (M.green ω) t g (U t ω)) ∧
        TendstoInMeasure M.probability
          (fun t ω => @dist State D.1.toPseudoMetricSpace.toDist
            (U t ω) (f (M.noiseShift (t : ℝ) ω)))
          AppendixC.positiveInfinity (fun _ => (0 : ℝ)) := by
  intro M hP hrecall B hB N D hD lam f hf hfInvariant g hg
  let : MeasurableSpace Ω := completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  obtain ⟨U, hUm, hU⟩ := exists_positive_time_borel_she_readouts ι P M lam g hg
  refine ⟨U, fun t => ⟨hUm t, hU.mono fun _ h => h t⟩, ?_⟩
  let F := AppendixC.stationaryDatum g
  have hF : F ∈ AppendixC.initialDataClass lam :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg.1 hg.2.1).2 hg.2.2
  let r (t : AppendixC.PositiveReal) : AppendixC.NonpositiveTime :=
    ⟨-(t : ℝ), (neg_neg_of_pos t.2).le⟩
  have hr (t : AppendixC.PositiveReal) : (r t).1 < 0 := neg_neg_of_pos t.2
  -- The forward guarded solution certifies the deterministic initial-data conditions.
  have hdata : GreensCDRP.she_initial_data (fun y => (g y : ℝ)) := by
    obtain ⟨ω, hω⟩ := hU.exists
    obtain ⟨_, hd, _⟩ := hω ⟨1, zero_lt_one⟩
    exact hd.1
  -- Select the backward state from the unshifted Green field at source time minus t.
  let HasRatios (t : AppendixC.PositiveReal) (ω : Ω) (v : State) :=
    ∀ x, is_line_source_ratio (M.green ω) F (r t) 0 0 0 x (v.1.1 x)
  have hSelect (t : AppendixC.PositiveReal) (ω : Ω) :
      ∃ v, (∃ v, HasRatios t ω v) → HasRatios t ω v := by
    classical
    by_cases h : ∃ v, HasRatios t ω v
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ => hv⟩
    · exact ⟨f ω, fun hv => (h hv).elim⟩
  let V (t : AppendixC.PositiveReal) (ω : Ω) : State := (hSelect t ω).choose
  have hV : ∀ᵐ ω ∂M.probability, ∀ t, HasRatios t ω (V t ω) := by
    filter_upwards [backward_borel_states_ae M lam g hg hdata] with ω hω
    exact fun t => (hSelect t ω).choose_spec (hω t)
  -- At a deterministic slope, the two signed cocycles agree almost surely.
  obtain ⟨W, Z, B₀, hW, hrec, hZ, hB₀, _, hfields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  have hNonexceptional : ∀ᵐ ω ∂M.probability, lam ∉ exceptionalSlopes (B ω) := by
    have hSign := original_noise_busemann_fixed_slope_sign_eq ι P W hW hrec Z hZ B₀ hB₀ lam
    rw [← hP] at hSign
    filter_upwards [hSign, hfields] with ω hSign hfields
    intro ⟨s, x, t, y, hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y)))
      (show B ω lam .minus = B ω lam .plus from hfields.2 ▸ hSign))
  have hSource : Tendsto (fun t => (r t).1) AppendixC.positiveInfinity atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_comap
  have hBackward : ∀ᵐ ω ∂M.probability,
      Tendsto (fun t => V t ω) AppendixC.positiveInfinity (𝓝 (f ω)) := by
    filter_upwards [model_line_ratios_one_event ι P M hP hrecall B hB, hNonexceptional, hf, hV]
      with ω hLine hNonexceptional hf hV
    obtain ⟨hLimit, K, c, R, hK, hc, _, hBound⟩ := hLine lam F hF
    obtain ⟨heq, hLimit⟩ := hLimit hNonexceptional
    -- The ratios converge uniformly on compact spatial sets to the attractor profile.
    have hUniform (J : Set ℝ) (hJ : IsCompact J) :
        TendstoUniformlyOn (fun t x => (V t ω).1.1 x) (f ω).1.1
          AppendixC.positiveInfinity J := by
      obtain ⟨C, hC, hBall⟩ := hJ.isBounded.subset_closedBall_lt (0 : ℝ) 0
      refine Metric.tendstoUniformlyOn_iff.mpr fun eps heps => ?_
      obtain ⟨R', _, hApprox⟩ := hLimit C eps hC heps
      filter_upwards [hSource.eventually (eventually_le_atBot R')] with t ht
      intro x hx
      have hxC : |x| ≤ C := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hBall hx
      have hBox : ((0, 0), (0, x)) ∈ ratioEndpointBox C :=
        ⟨by simpa only [abs_zero] using hC.le, by simpa only [abs_zero] using hC.le,
          by simpa only [abs_zero] using hC.le, hxC⟩
      obtain ⟨v, hv, hNear⟩ := hApprox (r t) ht _ hBox
      have hTarget : (f ω).1.1 x =
          Real.exp (unsignedBusemann (B ω) ⟨lam, heq⟩ ((0, 0), (0, x))) := hf.1 x
      simpa only [Real.dist_eq, hTarget, line_source_ratio_unique _ _ _ _ _ _ (hV t x) hv,
        abs_sub_comm] using hNear
    -- The spatial majorant passes to the backward state by uniqueness of each ratio.
    have hMajorant : ∀ᶠ t in AppendixC.positiveInfinity, ∀ x,
        (V t ω).1.1 x ≤ K * Real.exp (c * |x|) := by
      filter_upwards [hSource.eventually (eventually_le_atBot R)] with t ht
      intro x
      obtain ⟨v, hv, hle⟩ := hBound (r t) ht x
      exact (line_source_ratio_unique _ _ _ _ _ _ (hV t x) hv).trans_le hle
    exact tendsto_state_of_guarded_line_ratios (M.green ω) F r AppendixC.positiveInfinity
      (fun t => V t ω) (f ω) (Eventually.of_forall hV) hUniform ⟨K, c, hK, hc, hMajorant⟩
  -- Compare readouts at a fixed duration by translating both endpoints of the kernel.
  have hShift (t : AppendixC.PositiveReal) :
      V t =ᵐ[M.probability] fun ω => U t (M.noiseShift (-(t : ℝ)) ω) := by
    have hUshift := (M.shiftPreserving (-(t : ℝ))).quasiMeasurePreserving.ae hU
    filter_upwards [hV, hUshift, green_shift_covariance_provider M (-(t : ℝ))]
      with ω hV hUshift hGreen
    apply Subtype.ext
    apply Subtype.ext
    funext x
    refine line_source_ratio_unique _ _ _ _ _ _ (hV t x) ?_
    obtain ⟨d, hd, hn⟩ := hUshift t
    obtain ⟨n, hn, hx⟩ := hn x
    exact stationary_line_ratio_of_guarded_values (M.green ω)
      (M.green (M.noiseShift (-(t : ℝ)) ω)) (r t) (hr t) 0 t.1 t.2 g
      (fun x y => by
        simpa only [r, AppendixC.green, zero_add, add_neg_cancel] using hGreen 0 y t.1 x t.2)
      x d n _ hd hn hx
  let distance := @dist State D.1.toPseudoMetricSpace.toDist
  -- The frozen metric induces exactly the state topology used in the backward limit.
  have hDist : Continuous (fun p : State × State => distance p.1 p.2) := by
    have hcont := @continuous_dist State D.1.toPseudoMetricSpace
    rw [hD.1] at hcont
    exact hcont
  let errorBack (t : AppendixC.PositiveReal) (ω : Ω) := distance (V t ω) (f ω)
  let errorForward (t : AppendixC.PositiveReal) (ω : Ω) :=
    distance (U t ω) (f (M.noiseShift (t : ℝ) ω))
  have hError (t : AppendixC.PositiveReal) :
      errorBack t =ᵐ[M.probability] errorForward t ∘ M.noiseShift (-(t : ℝ)) := by
    filter_upwards [hShift t] with ω hω
    have hcancel : M.noiseShift (t : ℝ) (M.noiseShift (-(t : ℝ)) ω) = ω := by
      rw [← M.shift_add, add_neg_cancel, M.shift_zero]
    simp only [errorBack, errorForward, Function.comp_apply, hω, hcancel]
  have hForwardMeasurable (t : AppendixC.PositiveReal) : Measurable (errorForward t) := by
    let : PolishSpace State := normalized_profile_polish.1
    exact hDist.measurable.comp ((hUm t).prodMk
      (hfInvariant.1.comp (M.noiseShift (t : ℝ)).measurable))
  have hBackLimit : ∀ᵐ ω ∂M.probability,
      Tendsto (fun t => errorBack t ω) AppendixC.positiveInfinity (𝓝 0) := by
    filter_upwards [hBackward] with ω hω
    have hZero : distance (f ω) (f ω) = 0 := @dist_self State D.1.toPseudoMetricSpace (f ω)
    rw [← hZero]
    exact hDist.continuousAt.tendsto.comp (hω.prodMk_nhds (tendsto_const_nhds (x := f ω)))
  -- Apply a.e.-to-in-measure convergence along every sequence of durations tending to infinity.
  have hInMeasure : TendstoInMeasure M.probability errorBack AppendixC.positiveInfinity
      (fun _ => (0 : ℝ)) := by
    let : AppendixC.positiveInfinity.IsCountablyGenerated := by
      unfold AppendixC.positiveInfinity
      infer_instance
    intro eps heps
    apply tendsto_of_seq_tendsto
    intro a ha
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (((hForwardMeasurable (a n)).comp
        (M.noiseShift (-(a n : ℝ))).measurable).aestronglyMeasurable).congr (hError (a n)).symm)
      (hBackLimit.mono fun ω hω => hω.comp ha) eps heps
  -- The inverse shift preserves the probability of each error-threshold event.
  intro eps heps
  have hLaw (t : AppendixC.PositiveReal) :
      M.probability {ω | eps ≤ edist (errorBack t ω) 0} =
        M.probability {ω | eps ≤ edist (errorForward t ω) 0} := by
    calc
      _ = M.probability ((M.noiseShift (-(t : ℝ))) ⁻¹'
          {ω | eps ≤ edist (errorForward t ω) 0}) := by
        apply measure_congr
        filter_upwards [hError t] with ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, hω]
      _ = _ := (M.shiftPreserving (-(t : ℝ))).measure_preimage_equiv _
  simpa only [hLaw] using hInMeasure eps heps

end KPZErgodicity

end
