module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasForwardLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasSampledPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
import KPZErgodicity.Proofs.RealizationTransfer.Compat
import KPZErgodicity.Main.Synchronization.PositiveTimeBorelReadouts
import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import KPZErgodicity.State.NormalizedProfiles
import GreensCDRP.Mild.SuperpositionMeasurable
import GreensCDRP.Chaos.Positivity.Positive
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import HermiteSobolev.Space.Inclusion

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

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
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (lam : ℝ) (g : ℝ → AppendixC.PositiveReal) (hg : g ∈ borelSlopeClass lam)
    (hdata : GreensCDRP.she_initial_data (fun y => (g y : ℝ))) :
    ∀ᵐ ω ∂M.probability, ∀ t : AppendixC.PositiveReal, ∃ v : State,
      ∀ x, is_line_source_ratio (M.green ω) (AppendixC.stationaryDatum g)
        ⟨-(t : ℝ), (neg_neg_of_pos t.2).le⟩ 0 0 0 x (v.1.1 x) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- The common Green event allows all strictly ordered source and target times.
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω M.probability M.noise M.whiteNoise
    M.green M.rnField, GreensCDRP.isRnField_superposition_readout_ae Ω M.probability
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

private theorem measurable_borel_readouts {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (f₀ : State) (lam : ℝ) (g : ℝ → AppendixC.PositiveReal)
    (hg : g ∈ borelSlopeClass lam) :
    ∃ U : AppendixC.PositiveReal → Ω → State,
      (∀ t, Measurable (U t)) ∧
      (∀ᵐ ω ∂M.probability, ∀ t,
        is_positive_time_borel_she_state (M.green ω) t g (U t ω)) := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (g x : ℝ))
  let v (t : AppendixC.PositiveReal) (x : ℝ) (ω : Ω) :=
    GreensCDRP.superposition (M.green ω) 1 0 t.1 x t.2 μ
  have hv (t : AppendixC.PositiveReal) (x : ℝ) : Measurable (fun ω => (v t x ω).toReal) := by
    have harg : Measurable (fun ω : Ω => (ω, (⟨t.1, t.2⟩ : Set.Ioi (0 : ℝ)), x)) :=
      measurable_id.prodMk measurable_const
    exact ((GreensCDRP.measurable_superposition M.green M.rnField.1 1 0 μ).comp harg).ennreal_toReal
  -- Recover a measurable state from its rational superposition ratios.
  obtain ⟨R, hR, hRstate⟩ := exists_measurable_stateRationalRetraction f₀
  let U (t : AppendixC.PositiveReal) (ω : Ω) :=
    R (fun q : ℚ => (v t q ω).toReal / (v t 0 ω).toReal)
  refine ⟨U, fun t => hR.comp (Measurable.of_eval fun q => (hv t q).div (hv t 0)), ?_⟩
  -- Guarded solution values identify the rational ratios with the samplewise state.
  filter_upwards [positive_time_borel_she_states_ae M] with ω hω
  intro t
  obtain ⟨u, hu⟩ := hω lam g hg t
  obtain ⟨d, hd, hn⟩ := hu
  have hdv : d = (v t 0 ω).toReal := hd.2.2.2.2.2.1
  have hcoords : (fun q : ℚ => (v t q ω).toReal / (v t 0 ω).toReal) =
      fun q : ℚ => u.1.1 q := by
    funext q
    obtain ⟨n, hnx, hratio⟩ := hn (q : ℝ)
    have hnv : n = (v t q ω).toReal := hnx.2.2.2.2.2.1
    rw [← hdv, ← hnv, hratio]
  change is_positive_time_borel_she_state (M.green ω) t g
    (R (fun q : ℚ => (v t q ω).toReal / (v t 0 ω).toReal))
  rw [hcoords, hRstate]
  exact ⟨d, hd, hn⟩

private theorem tendsto_state_of_static_line_limit {ι' : Type*}
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ)
    (heq : lam ∈ equalSignDomain b) (F : AppendixC.InitialDatum)
    (hLimit : is_line_busemann_limit z b ⟨lam, heq⟩ F)
    (hBound : ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
      ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
        ∀ x : ℝ, ∃ v : ℝ,
          is_line_source_ratio z F r 0 0 0 x v ∧ v ≤ K * Real.exp (c * |x|))
    (l : Filter ι') (r : ι' → AppendixC.NonpositiveTime)
    (hSource : Tendsto (fun t => (r t).1) l atBot)
    (U : ι' → State) (f : State) (hf : is_attractor_state b lam .minus f)
    (hRatio : ∀ t x, is_line_source_ratio z F (r t) 0 0 0 x ((U t).1.1 x)) :
    Tendsto U l (𝓝 f) := by
  obtain ⟨K, c, R, hK, hc, _, hBound⟩ := hBound
  -- Restrict the compact endpoint estimate in `eq:buslim2` to the normalized profiles.
  have hUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun t x => (U t).1.1 x) f.1.1 l J := by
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
    have hTarget : f.1.1 x = Real.exp (unsignedBusemann b ⟨lam, heq⟩ ((0, 0), (0, x))) :=
      hf x
    simpa only [Real.dist_eq, hTarget, line_source_ratio_unique _ _ _ _ _ _ (hRatio t x) hv,
      abs_sub_comm] using hNear
  -- The spatial bound controls these same profiles in the state topology.
  have hMajorant : ∀ᶠ t in l, ∀ x, (U t).1.1 x ≤ K * Real.exp (c * |x|) := by
    filter_upwards [hSource.eventually (eventually_le_atBot R)] with t ht
    intro x
    obtain ⟨v, hv, hle⟩ := hBound (r t) ht x
    exact (line_source_ratio_unique _ _ _ _ _ _ (hRatio t x) hv).trans_le hle
  exact tendsto_state_of_guarded_line_ratios z F r l U f (Eventually.of_forall hRatio)
    hUniform ⟨K, c, hK, hc, hMajorant⟩

set_option linter.unusedVariables false in
/-- The limits `1f1s-weak` and `1f1s-tmp` of `cor:1f1s` use the same supplied
attractor graph and cocycle metric. The common line estimates are
`h_line_ratios_ae` from KM-PROVE-RT-SYNC-LINE-WIRE, and the canonical field projection is
`h_canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE. -/
theorem fixed_slope_borel_limits_of_deps
    (h_line_ratios_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B),
      ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
            F ∈ AppendixC.initialDataClass lam →
            (lam ∉ exceptionalSlopes (B ω) →
              ∃ heq : lam ∈ equalSignDomain (B ω),
                is_line_busemann_limit (M.green ω) (B ω) ⟨lam, heq⟩ F) ∧
            ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
              ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
                ∀ x : ℝ, ∃ v : ℝ,
                  is_line_source_ratio (M.green ω) F r 0 0 0 x v ∧
                  v ≤ K * Real.exp (c * |x|))
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω))) {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (lam : ℝ) (f : Ω → State)
    (hf : ∀ᵐ ω ∂M.probability,
      IsAttractorClass (B ω) lam .minus (f ω) ∧ IsAttractorClass (B ω) lam .plus (f ω))
    (hgraph : is_she_invariant_graph D f) :
    (∀ g ∈ borelSlopeClass lam, HasForwardLimit M D hD.1 g f) ∧
    ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
      ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
        ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
          HasSampledPullbackLimit M T hunbounded ω g (f ω) := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Construct the reference triple of `main:Bus` on the raw canonical space.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨p, hp, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨p, hp⟩
  let : IsProbabilityMeasure P.1 := hp.1
  obtain ⟨W₀, hW₀, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀, _⟩ := exists_busemann_process_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, _, hfields⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  -- Pull back `th:La:b` and the additive identity through this same projection.
  let : MeasurableSpace HDual := completedSigma P.1
  have hSign := hπ.quasiMeasurePreserving.ae
    (original_noise_busemann_fixed_slope_sign_eq ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ lam)
  have hAdd := hπ.quasiMeasurePreserving.ae
    (original_noise_busemann_additivity P.1 W₀ Z₀ B₀ hB₀)
  have hAttractor : ∀ᵐ ω ∂M.probability, lam ∉ exceptionalSlopes (B ω) ∧
      is_attractor_state (B ω) lam .minus (f ω) := by
    filter_upwards [hSign, hAdd, hfields, hf] with ω hSign hAdd hfields hf
    have hEqual : B ω lam .minus = B ω lam .plus := hfields.2 ▸ hSign
    have hCocycle : busemann_cocycle_identity (B ω) := hfields.2 ▸ hAdd
    -- Additivity normalizes the attractor representative at the origin.
    refine ⟨?_, (is_attractor_state_iff_normalize_provider _ hCocycle _ _ _).2 hf.1⟩
    rintro ⟨s, x, t, y, hne⟩
    exact hne (congrArg (fun b : ContinuousCocycle => b ((s, x), (t, y))) hEqual)
  -- The common line event applies to the static Borel data by `specialW`.
  have hLine := h_line_ratios_ae M B hB
  have hStatic (g : ℝ → AppendixC.PositiveReal) (hg : g ∈ borelSlopeClass lam) :
      AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg.1 hg.2.1).2 hg.2.2
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨ω₀, _⟩ := hAttractor.exists
    obtain ⟨U, hUm, hU⟩ := measurable_borel_readouts M (f ω₀) lam g hg
    refine ⟨U, fun t => ⟨hUm t, hU.mono fun _ h => h t⟩, ?_⟩
    let F := AppendixC.stationaryDatum g
    let r (t : AppendixC.PositiveReal) : AppendixC.NonpositiveTime :=
      ⟨-(t : ℝ), (neg_neg_of_pos t.2).le⟩
    have hr (t : AppendixC.PositiveReal) : (r t).1 < 0 := neg_neg_of_pos t.2
    -- The guarded forward readout certifies the deterministic initial-data conditions.
    have hdata : GreensCDRP.she_initial_data (fun y => (g y : ℝ)) := by
      obtain ⟨ω, hω⟩ := hU.exists
      obtain ⟨_, hd, _⟩ := hω ⟨1, zero_lt_one⟩
      exact hd.1
    -- Choose backward states in the unshifted Green field for all positive durations.
    let HasRatios (t : AppendixC.PositiveReal) (ω : Ω) (v : State) :=
      ∀ x, is_line_source_ratio (M.green ω) F (r t) 0 0 0 x (v.1.1 x)
    have hSelect (t : AppendixC.PositiveReal) (ω : Ω) :
        ∃ v, (∃ v, HasRatios t ω v) → HasRatios t ω v := by
      by_cases h : ∃ v, HasRatios t ω v
      · obtain ⟨v, hv⟩ := h
        exact ⟨v, fun _ => hv⟩
      · exact ⟨f ω, fun hv => (h hv).elim⟩
    let V (t : AppendixC.PositiveReal) (ω : Ω) : State := (hSelect t ω).choose
    have hV : ∀ᵐ ω ∂M.probability, ∀ t, HasRatios t ω (V t ω) := by
      filter_upwards [backward_borel_states_ae M lam g hg hdata] with ω hω
      exact fun t => (hSelect t ω).choose_spec (hω t)
    have hSource : Tendsto (fun t => (r t).1) AppendixC.positiveInfinity atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_comap
    -- Apply the guarded static line limit to the backward states.
    have hBackward : ∀ᵐ ω ∂M.probability,
        Tendsto (fun t => V t ω) AppendixC.positiveInfinity (𝓝 (f ω)) := by
      filter_upwards [hLine, hAttractor, hV] with ω hLine hAttractor hV
      obtain ⟨hLimit, hBound⟩ := hLine lam F (hStatic g hg)
      obtain ⟨heq, hLimit⟩ := hLimit hAttractor.1
      exact tendsto_state_of_static_line_limit _ _ _ heq _ hLimit hBound _ r hSource
        (fun t => V t ω) (f ω) hAttractor.2 hV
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
        (hgraph.1.comp (M.noiseShift (t : ℝ)).measurable))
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

  · intro T hT hunbounded
    let : Countable T := hT.to_subtype
    -- Intersect covariance and shifted readout events over the countable set of times.
    have hGreen := ae_all_iff.mpr (fun t : T => green_shift_covariance_provider M (-(t.1 : ℝ)))
    have hRead := ae_all_iff.mpr (fun t : T =>
      (M.shiftPreserving (-(t.1 : ℝ))).quasiMeasurePreserving.ae
        (positive_time_borel_she_states_ae M))
    have hCommon := hAttractor.and (hGreen.and (hRead.and hLine))
    obtain ⟨Nbad, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hCommon)
    refine ⟨Nbadᶜ, hNm.compl, (prob_compl_eq_zero_iff hNm.compl).mp ?_, ?_⟩
    · simpa only [compl_compl] using hNzero
    intro ω hω g hg
    obtain ⟨hAttractor, hGreen, hRead, hLine⟩ :=
      not_not.mp (fun hbad => hω (hNsub hbad))
    obtain ⟨hLimit, hBound⟩ := hLine lam (AppendixC.stationaryDatum g) (hStatic g hg)
    obtain ⟨heq, hApprox⟩ := hLimit hAttractor.1
    -- At each positive sample, select the guarded readout in the shifted Green field.
    have hReadAt (t : PositiveSampledTime T) : ∃ v : State,
        is_positive_time_borel_she_state (M.green (M.noiseShift (-(t.1 : ℝ)) ω))
          ⟨(t.1 : ℝ), t.2.2⟩ g v :=
      hRead ⟨t.1, t.2.1⟩ lam g hg ⟨(t.1 : ℝ), t.2.2⟩
    choose U hU using hReadAt
    refine ⟨U, hU, ?_⟩
    let r (t : PositiveSampledTime T) : AppendixC.NonpositiveTime :=
      ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩
    -- Translate the guarded numerator and denominator to source time minus t.
    have hRatio (t : PositiveSampledTime T) (x : ℝ) :
        is_line_source_ratio (M.green ω) (AppendixC.stationaryDatum g) (r t) 0 0 0 x
          ((U t).1.1 x) := by
      obtain ⟨d, hd, hn⟩ := hU t
      obtain ⟨n, hn, hx⟩ := hn x
      exact stationary_line_ratio_of_guarded_values (M.green ω)
        (M.green (M.noiseShift (-(t.1 : ℝ)) ω)) (r t) (neg_neg_of_pos t.2.2) 0 t.1 t.2.2 g
        (fun x y => by
          simpa only [r, AppendixC.green, zero_add, add_neg_cancel] using
            hGreen ⟨t.1, t.2.1⟩ 0 y t.1 x t.2.2) x d n _ hd hn hx
    have hDuration : Tendsto (fun t : PositiveSampledTime T => (t.1 : ℝ))
        (positiveSampledInfinity T) atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_comap
    have hSource : Tendsto (fun t => (r t).1) (positiveSampledInfinity T) atBot :=
      tendsto_neg_atTop_atBot.comp hDuration
    exact tendsto_state_of_static_line_limit _ _ _ heq _ hApprox hBound _ r hSource
      U (f ω) hAttractor.2 hRatio

end KPZErgodicity.RealizationTransfer.Proofs

end
