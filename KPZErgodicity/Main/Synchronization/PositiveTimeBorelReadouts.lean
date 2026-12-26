module

public import KPZErgodicity.Frozen.Main.Synchronization.BorelSlopeClass
public import KPZErgodicity.Frozen.Main.Synchronization.IsPositiveTimeBorelSheState
public import KPZErgodicity.Main.Data.StaticSufficiency
public import KPZErgodicity.AppendixC.Provider.InitialData.StationaryDatumMemInitialDataClassIff
public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import GreensCDRP.Convergence.SuperpositionReadouts
public import GreensCDRP.SHE.SolutionFromDataAux
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Analysis.HeatMeasurable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open AppendixCExtension
open scoped ENNReal

/-- `specialW` and `def:initF`: the density measure of a Borel slope datum
belongs to `icm`. -/
theorem borelSlopeClass_density_mem_icm (lam : ℝ)
    (g : ℝ → AppendixC.PositiveReal) (hg : g ∈ borelSlopeClass lam) :
    volume.withDensity (fun x => ENNReal.ofReal (g x : ℝ)) ∈ GreensCDRP.icm := by
  -- Apply the stationary case of the line-data criterion in `specialW`.
  have hclass : AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam :=
    (AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg.1 hg.2.1).2 hg.2.2
  have hne : NeBot AppendixC.negativeInfinity := by
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atBot : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hx => hx
  let _ := hne
  -- The slice estimate combines the slope tail bound and compact integrability.
  obtain ⟨r, hr⟩ := (eventually_slice_mem_icm_of_mem_initial_data_class_provider lam
    (AppendixC.stationaryDatum g) hclass).exists
  -- Every stationary slice has the same density.
  exact hr

private theorem she_initial_data_of_density_mem_icm
    (g : ℝ → AppendixC.PositiveReal) (hg : Measurable g)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (g x : ℝ)) ∈ GreensCDRP.icm) :
    GreensCDRP.she_initial_data (fun x => (g x : ℝ)) := by
  refine ⟨hg.subtype_val.aemeasurable, fun x => (g x).2, fun a ha => ⟨?_, ?_⟩⟩
  · exact ((show Continuous (fun x : ℝ => Real.exp (-(a * x ^ 2))) by fun_prop).measurable.mul
      hg.subtype_val).aestronglyMeasurable
  -- Express the Gaussian-weighted density integral against Lebesgue measure.
  · have hmass := hμ.2 a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ hg.subtype_val.ennreal_ofReal (by fun_prop)] at hmass
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos (-(a * x ^ 2))).le (g x).2.le)).mpr
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hmass
    rw [Pi.mul_apply, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- `cor:1f1s`(a)–(b) (KE21): on one regular Green event, every Borel
slope datum has a normalized SHE state at every positive duration.
The common event uses `GreensCDRP.isRnField_superposition_readout_ae`. -/
theorem positive_time_borel_she_states_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (g : ℝ → AppendixC.PositiveReal),
      g ∈ borelSlopeClass lam → ∀ t : AppendixC.PositiveReal,
        ∃ u : State, is_positive_time_borel_she_state (M.green ω) t g u := by
  let _ := M.isProbability
  -- Intersect positivity and the readout event before choosing the density measure.
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω M.probability M.noise M.whiteNoise
    M.green M.rnField, GreensCDRP.isRnField_superposition_readout_ae Ω M.probability
    M.noise M.whiteNoise M.green M.rnField] with ω hpos hread
  intro lam g hg t
  let μ := volume.withDensity (fun x => ENNReal.ofReal (g x : ℝ))
  have hμ : μ ∈ GreensCDRP.icm := borelSlopeClass_density_mem_icm lam g hg
  have hdata := she_initial_data_of_density_mem_icm g hg.1 hμ
  -- The evolved density is positive, continuous, and Gaussian integrable.
  obtain ⟨hfinite, hprofile, _⟩ := hread ⟨μ, hμ⟩ 0 t.1 1 t.2
  let f : Profile := ⟨_, hprofile⟩
  -- The normalized state uses the same guarded value at zero for every spatial point.
  have hvalue (x : ℝ) :
      GreensCDRP.she_solution_value (M.green ω) 1 0 t.1 x t.2 (fun y => (g y : ℝ))
        (f.1 x) :=
    GreensCDRP.she_solution_value_of_pos_finite (M.green ω) 1 0 t.1 x t.2
      (fun y => (g y : ℝ)) hdata (fun y => hpos 0 y t.1 x 1 t.2.le) (hfinite x).1.2
  exact ⟨normalize f, f.1 0, hvalue 0, fun x => ⟨f.1 x, hvalue x, rfl⟩⟩

private theorem measurable_positive_time_superposition
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (μ : Measure ℝ) [SFinite μ]
    (t : AppendixC.PositiveReal) (x : ℝ) :
    Measurable (fun ω => GreensCDRP.superposition (M.green ω) 1 0 t.1 x t.2 μ) := by
  -- Continuity in the source point and measurable Green evaluations give joint measurability.
  have hz : Measurable (fun p : Ω × ℝ =>
      M.green p.1 (⟨(0, p.2, t.1, x), t.2.le⟩, 1)) := by
    have h : Measurable (Function.uncurry fun y : ℝ => fun ω : Ω =>
        M.green ω (⟨(0, y, t.1, x), t.2.le⟩, 1)) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro ω
        exact (M.green ω).continuous.comp (by fun_prop)
      · intro y
        exact (ContinuousMap.measurable_eval _).comp M.rnField.1
    exact h.comp measurable_swap
  have hh : Measurable (fun p : Ω × ℝ => GreensCDRP.heat (t.1 - 0) (x - p.2)) :=
    GreensCDRP.measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
  -- Integrate the jointly measurable nonnegative kernel against the fixed initial measure.
  exact (hh.mul hz).ennreal_ofReal.lintegral_prod_right'

/-- `cor:1f1s`(a)–(b) (KE21): a Borel slope datum has state-valued measurable
readouts at positive durations, agreeing with the normalized SHE on a common event. -/
theorem exists_positive_time_borel_she_readouts
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual) (lam : ℝ)
      (g : ℝ → AppendixC.PositiveReal), g ∈ borelSlopeClass lam →
    ∃ U : AppendixC.PositiveReal → HermiteSobolev.HDual → State,
      (∀ t, Measurable (U t)) ∧
      (∀ᵐ ω ∂M.probability, ∀ t,
        is_positive_time_borel_she_state (M.green ω) t g (U t ω)) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  intro M lam g hg
  let μ := volume.withDensity (fun x => ENNReal.ofReal (g x : ℝ))
  let v (t : AppendixC.PositiveReal) (x : ℝ) (ω : HermiteSobolev.HDual) :=
    GreensCDRP.superposition (M.green ω) 1 0 t.1 x t.2 μ
  have hv (t : AppendixC.PositiveReal) (x : ℝ) : Measurable (fun ω => (v t x ω).toReal) :=
    (measurable_positive_time_superposition M μ t x).ennreal_toReal
  -- Use the unit profile as the state supplied to the measurable coordinate retraction.
  have hunit : (fun _ : ℝ => (1 : ℝ)) ∈ GreensCDRP.cicm := by
    refine ⟨continuous_const, fun _ => zero_lt_one, fun a ha => ?_⟩
    simp only [mul_one, ← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  let unitState : State := ⟨⟨_, hunit⟩, rfl⟩
  obtain ⟨R, hR, hRstate⟩ := exists_measurable_stateRationalRetraction unitState
  let U (t : AppendixC.PositiveReal) (ω : HermiteSobolev.HDual) :=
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

end KPZErgodicity

end
