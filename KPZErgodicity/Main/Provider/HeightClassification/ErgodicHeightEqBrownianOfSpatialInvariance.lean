module

public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.HeightClassification.HasHeightSlopes
public import KPZErgodicity.Frozen.Main.HeightClassification.IsErgodicHeightInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.IsHeightSpatiallyInvariant
public import KPZErgodicity.Frozen.Main.HeightClassification.IsInvariantHeightInitial
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarEqBrownianOfSpatialInvariance
import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology ENNReal NNReal

/-- The Hopf–Cole state reduction for `sec:KPZer`: this transports the two-sided
state path law to the singleton forward law and pulls invariant events back.
The path-law identification and invariant-event transfer are supplied here. -/
private theorem ergodic_singletonClassLaw_of_state
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_ergodic_initial M P) :
    is_ergodic_tuple_initial M.probability S (singletonClassLaw (P.map continuousStateClass)) := by
  obtain ⟨_, R, hRprob, hRshift, hRforward, hRerg⟩ := hP
  let := hRprob
  let c : State → RadonTuple 1 := fun f _ => continuousStateClass f
  let F : (ℝ → State) → (ℝ → RadonTuple 1) := fun p t => c (p t)
  have hc : Measurable c := Measurable.of_eval fun _ => continuous_continuousStateClass.measurable
  have hF : Measurable F := Measurable.of_eval fun t => hc.comp (measurable_pi_apply t)
  refine ⟨R.map F, inferInstance, ?_, ?_, ?_⟩
  · -- Applying the state-class map at each time commutes with time shifts.
    intro r
    have hshift : MeasurePreserving (stateShift r) R R :=
      ⟨Measurable.of_eval fun t => measurable_pi_apply (t + r), hRshift r⟩
    have hm : Measurable (tupleTimeShift r : (ℝ → RadonTuple 1) → ℝ → RadonTuple 1) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    exact (ErgodicTheory.measurePreserving_ae_factor R (stateShift r) (tupleTimeShift r) F
      hshift hm hF (ae_of_all _ fun _ => rfl)).map_eq
  · -- Restrict the same path to nonnegative times and use its given forward law.
    let restrictState : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
    let restrictTuple : (ℝ → RadonTuple 1) → (ℝ≥0 → RadonTuple 1) := fun p t => p t
    let C : (Set.Ici (0 : ℝ) → State) → (ℝ≥0 → RadonTuple 1) := fun p t => c (p ⟨t, t.2⟩)
    have hrestrictState : Measurable restrictState :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    have hrestrictTuple : Measurable restrictTuple :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    have hC : Measurable C := Measurable.of_eval fun t =>
      hc.comp (measurable_pi_apply (⟨(t : ℝ), t.2⟩ : Set.Ici (0 : ℝ)))
    change Measure.map restrictTuple (R.map F) = _
    rw [Measure.map_map hrestrictTuple hF]
    change Measure.map (C ∘ restrictState) R = _
    rw [← Measure.map_map hC hrestrictState, show R.map restrictState = forwardStateLaw M P
      from hRforward]
    -- Transport the independent sample and initial state through their respective maps.
    let readState : Sample M × State → (Set.Ici (0 : ℝ) → State) :=
      fun z t => sols M 0 t z.1 z.2
    let readTuple : Ω × RadonTuple 1 → (ℝ≥0 → RadonTuple 1) :=
      fun z t => tupleEvolution S z.1 ⟨(0, t), t.2⟩ z.2
    let b : Sample M × State → Ω × RadonTuple 1 := Prod.map Subtype.val c
    have hreadState : Measurable readState :=
      Measurable.of_eval ((readouts_measurable_provider M).1 0).2
    have hreadTuple : Measurable readTuple := Measurable.of_eval fun t =>
      Measurable.of_eval fun i => (hSm ⟨(0, t), t.2⟩).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hb : Measurable b := measurable_subtype_coe.prodMap hc
    obtain ⟨_, hsampleProb, hsample, _⟩ := sample_probability_provider M
    let := hsampleProb
    have hprod : Measure.map b ((sampleProbability M).prod P) =
        M.probability.prod (singletonClassLaw (P.map continuousStateClass)) := by
      have hsingle : Measurable (fun q : AppendixD.RadonQuotient => fun _ : Fin 1 => q) :=
        Measurable.of_eval fun _ => measurable_id
      rw [← Measure.map_prod_map _ _ measurable_subtype_coe hc, hsample, singletonClassLaw,
        Measure.map_map hsingle continuous_continuousStateClass.measurable]
      rfl
    -- The scalar theorem's graph identifies the same evolution at every time and coordinate.
    have hpoint : C ∘ readState = readTuple ∘ b := by
      funext z t i
      exact ((hS z.1.1 ⟨(0, t), t.2⟩ (continuousStateClass z.2) _).mp
        ((continuous_slice_evolution_provider M z.1 0 ⟨t, t.2⟩ z.2 _).mpr rfl)).symm
    change Measure.map C (Measure.map readState ((sampleProbability M).prod P)) =
      Measure.map readTuple _
    rw [Measure.map_map hC hreadState, hpoint, ← Measure.map_map hreadTuple hb, hprod]
  · -- Pull an invariant event back to the state path at each fixed time shift.
    intro A hA hAshift
    rw [Measure.map_apply hF hA]
    apply hRerg (F ⁻¹' A) (hF hA)
    intro r
    exact ae_of_ae_map hF.aemeasurable (hAshift r)

-- The ergodicity premise already includes stationarity of the initial state law.
-- The scalar premise's `Type*` introduces `u_1`, which the height model shares.
set_option linter.unusedVariables false in
/-- In `cor:KPZerg.ii`, the Hopf–Cole reduction from `sec:KPZer` transports a
temporally ergodic height law and its nonzero spatial shift to the scalar setting.
The singleton forward-law and invariant-event transfers are supplied by Lean;
`cor:erg.ii` then gives the common slope and Brownian class law. The scalar result
is `ergodic_scalar_eq_brownian_of_spatial_invariance_provider` from
`KM-PROVE-MAIN-SCALAR-SHIFT`. -/
theorem ergodic_height_eq_brownian_of_spatial_invariance_provider_of_deps
    (h_ergodic_scalar_eq_brownian_of_spatial_invariance_provider :
      ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
        (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q),
        ∃ T : ℝ → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
          (∀ a q q', is_class_spatial_shift a q q' ↔ T a q = q') ∧
          (∀ a, Measurable (T a)) ∧ ∃ S : QuotientEvolution Ω,
          (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
            is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
            ν ≠ Measure.dirac cemeteryClass →
            (∃ a : ℝ, a ≠ 0 ∧ MeasurePreserving (T a) ν ν) →
            ∃ lam : ℝ, (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) ∧
              ν = brownianClassLaw Q lam)
    {Ω : Type u_1} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : is_invariant_height_initial M ν) (hν : is_ergodic_height_initial M ν)
    (hshift : ∃ a : ℝ, a ≠ 0 ∧ is_height_spatially_invariant ν a) :
    ∃ lam : ℝ, (∀ᵐ h ∂ν, has_height_slopes h lam lam) ∧
      ν = brownianHeightLaw Q lam := by
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace State := normalized_profile_polish.1
  obtain ⟨_, _, _, _, hleft, hright, hexp, hlog⟩ := exp_log_homeomorphisms_provider
  have hc : Measurable continuousStateClass := continuous_continuousStateClass.measurable
  have hh : Measurable heightStateClass := hc.comp hexp.measurable
  let P := ν.map expHeightState
  let μ := ν.map heightStateClass
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (ν.map expHeightState))
  have hμprob : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (ν.map heightStateClass))
  have hμ : μ = P.map continuousStateClass :=
    (Measure.map_map hc hexp.measurable).symm
  obtain ⟨T, hT, hTm, S, hS, hSm, hscalar⟩ :=
    h_ergodic_scalar_eq_brownian_of_spatial_invariance_provider M Q hQ
  -- The exponential law gives an ergodic path on the scalar theorem's continuous slice.
  have herg : is_ergodic_tuple_initial M.probability S (singletonClassLaw μ) := by
    rw [hμ]
    exact ergodic_singletonClassLaw_of_state M S hS hSm P hν
  have hnoncemetery : μ ≠ Measure.dirac cemeteryClass := by
    have hpre : heightStateClass ⁻¹' {cemeteryClass} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun h =>
        continuousStateClass_ne_cemeteryClass (expHeightState h)
    intro heq
    have hzero : μ {cemeteryClass} = 0 := by
      rw [show μ = ν.map heightStateClass from rfl, Measure.map_apply hh (measurableSet_singleton _),
        hpre, measure_empty]
    rw [heq, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hzero
    exact one_ne_zero hzero
  -- The two shift graphs intertwine the very same nonzero translation.
  obtain ⟨a, ha, U, hU, hUp⟩ := hshift
  have hcomm (h : HeightState) : heightStateClass (U h) = T a (heightStateClass h) :=
    ((hT a _ _).mp ((hU h (U h)).mpr rfl)).symm
  have hshiftμ : MeasurePreserving (T a) μ μ :=
    ErgodicTheory.measurePreserving_ae_factor ν U (T a) heightStateClass
      hUp (hTm a) hh (ae_of_all _ hcomm)
  -- Apply scalar classification with the same Brownian law and shift witness.
  obtain ⟨lam, hslopes, hlaw⟩ := hscalar μ hμprob herg hnoncemetery ⟨a, ha, hshiftμ⟩
  refine ⟨lam, ?_, ?_⟩
  · -- Exponentiate each height representative, then take its logarithm in the slopes.
    filter_upwards [ae_of_ae_map hh.aemeasurable hslopes] with h hs
    intro f hf
    have hnorm : normalize (expHeightProfile f) = expHeightState h := by
      rw [← hf, normalizeHeight]
      exact (hright _).symm
    have hlim := hs.2 (expHeightProfile f) (congrArg continuousStateClass hnorm)
    simpa only [show ∀ x : ℝ, (expHeightProfile f).1 x = Real.exp (f.1 x) from fun _ => rfl,
      Real.log_exp] using hlim
  · -- Injectivity of the measurable slice recovers the state law, then log recovers heights.
    have hstate : P = brownianStateLaw Q lam := by
      apply (continuous_continuousStateClass.measurableEmbedding
        injective_continuousStateClass).map_injective
      exact hμ.symm.trans hlaw
    calc
      ν = P.map logDensityState := by
        change ν = (ν.map expHeightState).map logDensityState
        rw [Measure.map_map hlog.measurable hexp.measurable,
          show logDensityState ∘ expHeightState = id from funext hleft, Measure.map_id]
      _ = brownianHeightLaw Q lam := congrArg (Measure.map logDensityState) hstate

/-- A spatially invariant ergodic height law is Brownian, as in `cor:KPZerg.ii`. -/
theorem ergodic_height_eq_brownian_of_spatial_invariance_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : is_invariant_height_initial M ν) (hν : is_ergodic_height_initial M ν)
    (hshift : ∃ a : ℝ, a ≠ 0 ∧ is_height_spatially_invariant ν a) :
    ∃ lam : ℝ, (∀ᵐ h ∂ν, has_height_slopes h lam lam) ∧
      ν = brownianHeightLaw Q lam := by
  exact ergodic_height_eq_brownian_of_spatial_invariance_provider_of_deps
    ergodic_scalar_eq_brownian_of_spatial_invariance_provider M Q hQ ν hstat hν hshift

end KPZErgodicity

end
