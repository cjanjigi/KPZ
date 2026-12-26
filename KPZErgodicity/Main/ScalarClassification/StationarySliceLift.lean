module

public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.Main.Evolution.Composition
import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
import GreensCDRP.InitialConditions.Provider.Explosion
import GreensCDRP.Convergence.SuperpositionReadouts

/-! Stationary support and the continuous-state lift in `sec:unique`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped ENNReal NNReal

private theorem density_class_normalize (f : Profile) :
    AppendixD.quotientProjection (radonState (density f)) =
      continuousStateClass (normalize f) := by
  let a : ℝ≥0 := ⟨f.1 0, (f.2.2.1 0).le⟩
  have hscale : density f = a • density (normalize f).1 := by
    have hfactor : (fun x => ENNReal.ofReal (f.1 x)) =
        (a : ℝ≥0∞) • (fun x => ENNReal.ofReal (f.1 x / f.1 0)) := by
      funext x
      change ENNReal.ofReal (f.1 x) = (a : ℝ≥0∞) * ENNReal.ofReal (f.1 x / f.1 0)
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (p := (a : ℝ)) (q := f.1 x / f.1 0) a.2]
      exact congrArg ENNReal.ofReal (mul_div_cancel₀ (f.1 x) (f.2.2.1 0).ne').symm
    change volume.withDensity (fun x => ENNReal.ofReal (f.1 x)) =
      a • volume.withDensity (fun x => ENNReal.ofReal (f.1 x / f.1 0))
    rw [hfactor]
    exact withDensity_smul' (a : ℝ≥0∞) _ ENNReal.coe_ne_top
  change AppendixD.quotientProjection (radonState (density f)) =
    AppendixD.quotientProjection (radonState (density (normalize f).1))
  apply Quotient.sound
  rw [radonState_density, radonState_density]
  exact ⟨a, f.2.2.1 0, hscale⟩

private theorem quotient_hits_cemetery_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (habsorb : ∀ ω st, S ω st cemeteryClass = cemeteryClass) :
    ∀ᵐ ω ∂M.probability, ∀ q, q ∉ nonexplosiveClasses →
      ∃ n : ℕ, S ω ⟨(0, n), Nat.cast_nonneg n⟩ q = cemeteryClass := by
  classical
  let := M.isProbability
  filter_upwards [GreensCDRP.Provider.measureToMeasurePartitionFunction_eq_top_of_gaussian_threshold
    Ω M.probability M.noise M.whiteNoise M.green M.rnField,
    compact_mass_explosion_absorbing_provider M] with ω hexplode hexplodeAbsorbing
  intro q
  refine Quotient.inductionOn q ?_
  intro f hq
  cases f with
  | inr u =>
    cases u
    exact ⟨0, habsorb ω _⟩
  | inl m =>
    -- A full-support representative outside ICM fails a Gaussian mass test.
    let : IsFiniteMeasureOnCompacts m.1.1 := m.1.2
    have hm : m.1.1 ≠ 0 := by
      intro hz
      have hsupp := m.2
      rw [hz, Measure.support_zero] at hsupp
      exact Set.empty_ne_univ hsupp
    have hbad : ¬ ∀ a : ℝ, 0 < a →
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂m.1.1) < ∞ :=
      fun h => hq ⟨m, ⟨hm, h⟩, rfl⟩
    push Not at hbad
    obtain ⟨a, ha, hmass⟩ := hbad
    have hinf := top_unique hmass
    -- Choose an integer time whose heat threshold is below the bad exponent.
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (1 / (2 * a)))
    have hnpos : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
    have hna : 1 / (2 * a) < (n : ℝ) := (le_max_right _ _).trans_lt hn
    have hthreshold : 1 / (2 * ((n : ℝ) - 0)) < a := by
      rw [sub_zero, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hna
      nlinarith only [hna]
    -- Use the compact interval itself as the terminal test measure.
    let K := Set.Icc (0 : ℝ) 1
    let ζ := (volume : Measure ℝ).restrict K
    have hζ : ζ ≠ 0 := by
      intro hz
      have hz' := congrArg (fun η : Measure ℝ => η Set.univ) hz
      simp [ζ, K, Real.volume_Icc] at hz'
    have htop := hexplode m.1.1 ζ hm hζ 0 n hnpos
      ((ENNReal.ofReal_lt_ofReal_iff ha).2 hthreshold |>.trans_le
        (le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le (Or.inl hinf) le_rfl)))) 1
    have hcompactMass : sheEvolution (M.green ω) n 0 hnpos.le m.1.1 K = ∞ := by
      rw [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hnpos,
        withDensity_apply _ measurableSet_Icc]
      exact htop
    -- The accepted absorbing provider turns this compact explosion into the
    -- cemetery state at the chosen time.
    have hcem : radonEvolution (M.green ω) ⟨(0, n), hnpos.le⟩ (Sum.inl m) =
        AppendixD.cemetery := by
      obtain ⟨hfirst, _⟩ := hexplodeAbsorbing m 0 n (n + 1) hnpos
        (by exact_mod_cast Nat.lt_succ_self n) ⟨K, isCompact_Icc, hcompactMass⟩
      exact hfirst
    refine ⟨n, (hS ω _ _ _).mp ⟨Sum.inl m, rfl, ?_⟩⟩
    exact congrArg AppendixD.quotientProjection hcem

private theorem quotient_regularizes_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') :
    ∀ᵐ ω ∂M.probability, ∀ q ∈ nonexplosiveClasses, ∀ (t : ℝ) (ht : 0 < t),
      S ω ⟨(0, t), ht.le⟩ q ∈ continuousClasses := by
  let := M.isProbability
  filter_upwards [GreensCDRP.isRnField_superposition_readout_ae
    Ω M.probability M.noise M.whiteNoise M.green M.rnField] with ω hreg
  rintro q ⟨m, hm, rfl⟩ t ht
  -- The positive finite readout is a CICM density at every strict time.
  obtain ⟨hfinite, hprofile, _⟩ := hreg ⟨m.1.1, hm⟩ 0 t 1 ht
  let f : Profile := ⟨_, hprofile⟩
  have hdensity : sheEvolution (M.green ω) t 0 ht.le m.1.1 = density f := by
    rw [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left ht, density]
    refine congrArg (volume.withDensity) (funext fun x => ?_)
    exact (ENNReal.ofReal_toReal (hfinite x).1.2.ne).symm
  -- Read the same quotient graph using this representative and normalize its density.
  use normalize f
  symm
  apply (hS ω _ _ _).mp
  refine ⟨Sum.inl m, rfl, ?_⟩
  change AppendixD.quotientProjection
    (radonState (sheEvolution (M.green ω) t 0 ht.le m.1.1)) = _
  rw [hdensity, density_class_normalize]

private theorem map_singleton_forward
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : QuotientEvolution Ω)
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν] :
    Measure.map (fun p : ℝ≥0 → RadonTuple 1 => fun t => p t 0)
      (tuplePathLaw P (singletonClassLaw ν) S) = quotientPathLaw P ν S := by
  let j : AppendixD.RadonQuotient → RadonTuple 1 := fun q _ => q
  let G : Ω × RadonTuple 1 → (ℝ≥0 → RadonTuple 1) :=
    fun z t i => S z.1 ⟨(0, t), t.2⟩ (z.2 i)
  let F : (ℝ≥0 → RadonTuple 1) → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun p t => p t 0
  have hj : Measurable j := Measurable.of_eval fun _ => measurable_id
  have hG : Measurable G := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (hSm ⟨(0, t), t.2⟩).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hF : Measurable F := Measurable.of_eval fun t =>
    (measurable_pi_apply 0).comp (measurable_pi_apply t)
  change Measure.map F (Measure.map G (P.prod (ν.map j))) = _
  -- The product with the singleton tuple is the pushforward of the scalar product.
  rw [show P.prod (ν.map j) = Measure.map (Prod.map id j) (P.prod ν) by
    rw [← Measure.map_prod_map P ν measurable_id hj, Measure.map_id],
    Measure.map_map hG (measurable_id.prodMap hj),
    Measure.map_map hF (hG.comp (measurable_id.prodMap hj))]
  rfl

private theorem stationary_continuous_support
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν]
    (Q : Measure (ℝ → RadonTuple 1)) [IsProbabilityMeasure Q]
    (hshift : ∀ r : ℝ, Measure.map (tupleTimeShift r) Q = Q)
    (herg : is_tuple_shift_ergodic Q)
    (hforward : Measure.map (fun p : ℝ → RadonTuple 1 => fun t : ℝ≥0 => p t 0) Q =
      quotientPathLaw M.probability ν S)
    (hne : ν ≠ Measure.dirac cemeteryClass) :
    ν continuousClasses = 1 ∧
      ∀ r : ℝ, Measure.map (fun p : ℝ → RadonTuple 1 => p r 0) Q = ν := by
  let := M.isProbability
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let F : (ℝ → RadonTuple 1) → (ℝ≥0 → AppendixD.RadonQuotient) := fun p t => p t 0
  let G : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun z t => S z.1 ⟨(0, t), t.2⟩ z.2
  have hF : Measurable F := Measurable.of_eval fun t =>
    (measurable_pi_apply 0).comp (measurable_pi_apply (t : ℝ))
  have hG : Measurable G := Measurable.of_eval fun t => hSm ⟨(0, t), t.2⟩
  obtain ⟨T, hT, _, hzero, habsorb, _⟩ := exists_measurable_quotient_evolution_provider M
  have hST : S = T := by
    funext ω st q
    exact (hS ω st q _).mp ((hT ω st q _).mpr rfl)
  rw [← hST] at hzero habsorb
  -- Time zero identifies the initial marginal; stationarity identifies every other one.
  have hstat (r : ℝ) : MeasurePreserving (tupleTimeShift r) Q Q :=
    ⟨Measurable.of_eval (fun t => measurable_pi_apply (t + r)), hshift r⟩
  let ev (r : ℝ) (p : ℝ → RadonTuple 1) : AppendixD.RadonQuotient := p r 0
  have hev (r : ℝ) : Measurable (ev r) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply r)
  have hinit : Measure.map (ev 0) Q = ν := by
    change Measure.map ((fun p : ℝ≥0 → AppendixD.RadonQuotient => p 0) ∘ F) Q = ν
    rw [← Measure.map_map (measurable_pi_apply 0) hF, hforward]
    change Measure.map (fun p : ℝ≥0 → AppendixD.RadonQuotient => p 0)
      (Measure.map G (M.probability.prod ν)) = ν
    rw [Measure.map_map (measurable_pi_apply 0) hG]
    have heq : (fun p : ℝ≥0 → AppendixD.RadonQuotient => p 0) ∘ G = Prod.snd := by
      funext z
      exact hzero z.1 0 z.2
    rw [heq, (measurePreserving_snd (μ := M.probability) (ν := ν)).map_eq]
  have hmarginal (r : ℝ) : Measure.map (ev r) Q = ν := by
    have heq : ev r = ev 0 ∘ tupleTimeShift r := by
      funext p
      simp only [ev, Function.comp_apply, tupleTimeShift, zero_add]
    rw [heq, ← Measure.map_map (hev 0) (hstat r).measurable, hshift r, hinit]
  have hforwardMarginal (t : ℝ≥0) :
      Measure.map (fun p : ℝ≥0 → AppendixD.RadonQuotient => p t)
        (Measure.map G (M.probability.prod ν)) = ν := by
    change Measure.map (fun p : ℝ≥0 → AppendixD.RadonQuotient => p t)
      (quotientPathLaw M.probability ν S) = ν
    rw [← hforward, Measure.map_map (measurable_pi_apply t) hF]
    exact hmarginal t
  let C : Set AppendixD.RadonQuotient := {cemeteryClass}
  have hC : MeasurableSet C := measurableSet_singleton _
  let A (r : ℝ) := ev r ⁻¹' C
  have hA (r : ℝ) : MeasurableSet (A r) := hev r hC
  have hmass (r : ℝ) : Q (A r) = ν C := by
    rw [← hmarginal r, Measure.map_apply (hev r) hC]
  -- KE56's stationary support reduction starts with cemetery absorption; equal
  -- marginals then give invariance modulo null sets.
  have hstay (r : ℝ) (hr : 0 ≤ r) : A 0 ≤ᵐ[Q] A r := by
    let t : ℝ≥0 := ⟨r, hr⟩
    let B : Set (ℝ≥0 → AppendixD.RadonQuotient) :=
      {p | p 0 ∈ C → p t ∈ C}
    have hB : MeasurableSet B :=
      (hC.preimage (measurable_pi_apply 0)).imp (hC.preimage (measurable_pi_apply t))
    have hpush : Measure.map F Q = Measure.map G (M.probability.prod ν) := hforward
    change F ⁻¹' B ∈ ae Q
    rw [← mem_ae_map_iff hF.aemeasurable hB, hpush,
      mem_ae_map_iff hG.aemeasurable hB]
    exact ae_of_all _ fun z hz =>
      show G z t ∈ C from by
        change G z 0 ∈ C at hz
        have hz₀ : G z 0 = z.2 := hzero z.1 0 z.2
        rw [hz₀] at hz
        have hz' : z.2 = cemeteryClass := hz
        change S z.1 ⟨(0, r), hr⟩ z.2 ∈ C
        rw [hz', habsorb]
        exact Set.mem_singleton _
  have heqPos (r : ℝ) (hr : 0 ≤ r) : A 0 =ᵐ[Q] A r :=
    ae_eq_of_ae_subset_of_measure_ge (hstay r hr) (le_of_eq ((hmass r).trans (hmass 0).symm))
      (hA 0).nullMeasurableSet (measure_ne_top Q _)
  have hinvariant (r : ℝ) : ∀ᵐ p ∂Q, tupleTimeShift r p ∈ A 0 ↔ p ∈ A 0 := by
    by_cases hr : 0 ≤ r
    · filter_upwards [heqPos r hr] with p hp
      change (p (0 + r) 0 ∈ C ↔ p 0 0 ∈ C)
      rw [zero_add]
      exact Iff.of_eq hp.symm
    · have hneg := heqPos (-r) (neg_nonneg.mpr (le_of_not_ge hr))
      filter_upwards [(hstat r).quasiMeasurePreserving.ae hneg] with p hp
      change (p (0 + r) 0 ∈ C ↔ p 0 0 ∈ C)
      change (p (0 + r) 0 ∈ C) = (p (-r + r) 0 ∈ C) at hp
      rw [neg_add_cancel] at hp
      exact Iff.of_eq hp
  have hzeroC : ν C = 0 := by
    rcases herg (A 0) (hA 0) hinvariant with hz | ho
    · exact (hmass 0).symm.trans hz
    · have hfull : ν C = 1 := (hmass 0).symm.trans ho
      have hmem := (mem_ae_iff_prob_eq_one hC).mpr hfull
      apply False.elim
      apply hne
      calc
        ν = ν.restrict C := (Measure.restrict_eq_self_of_ae_mem hmem).symm
        _ = Measure.dirac cemeteryClass := by
          change ν.restrict {cemeteryClass} = _
          rw [Measure.restrict_singleton, show ν {cemeteryClass} = 1 from hfull, one_smul]
  -- The same forward process avoids the cemetery at every integer time almost surely.
  have hsafe (n : ℕ) : ∀ᵐ z ∂M.probability.prod ν,
      S z.1 ⟨(0, n), Nat.cast_nonneg n⟩ z.2 ≠ cemeteryClass := by
    let t : ℝ≥0 := ⟨n, Nat.cast_nonneg n⟩
    have hpre : MeasurableSet ((fun p : ℝ≥0 → AppendixD.RadonQuotient => p t) ⁻¹' Cᶜ) :=
      hC.compl.preimage (measurable_pi_apply t)
    have hgood : Cᶜ ∈ ae ν := by
      rw [mem_ae_iff, compl_compl]
      exact hzeroC
    rw [← hforwardMarginal t, mem_ae_map_iff (measurable_pi_apply t).aemeasurable hC.compl,
      mem_ae_map_iff hG.aemeasurable hpre] at hgood
    exact hgood
  have hadmissible : ∀ᵐ z ∂M.probability.prod ν, z.2 ∈ nonexplosiveClasses := by
    have hexplode := (Measure.quasiMeasurePreserving_fst (μ := M.probability) (ν := ν)).ae (quotient_hits_cemetery_ae M S hS habsorb)
    filter_upwards [ae_all_iff.mpr hsafe, hexplode] with z hz hω
    by_contra hn
    obtain ⟨n, hcem⟩ := hω z.2 hn
    exact hz n hcem
  -- Positive-time regularization and the time-one marginal give continuous support.
  have htimeOne : ∀ᵐ z ∂M.probability.prod ν,
      S z.1 ⟨(0, 1), zero_le_one⟩ z.2 ∈ continuousClasses := by
    filter_upwards [hadmissible,
      (Measure.quasiMeasurePreserving_fst (μ := M.probability) (ν := ν)).ae (quotient_regularizes_ae M S hS)] with z hz hω
    exact hω z.2 hz 1 zero_lt_one
  let t : ℝ≥0 := 1
  have hmeas : MeasurableSet continuousClasses := radon_state_spaces_borel_provider.2.2.1
  refine ⟨(mem_ae_iff_prob_eq_one hmeas).mp ?_, hmarginal⟩
  rw [← hforwardMarginal t, mem_ae_map_iff (measurable_pi_apply t).aemeasurable hmeas,
    mem_ae_map_iff hG.aemeasurable (hmeas.preimage (measurable_pi_apply t))]
  exact htimeOne

/-- `Radon509` and `sec:unique`: the KE56 stationary support reduction, using
the strict-time readout and absorbing-cemetery inputs, shows that a
noncemetery ergodic scalar quotient law is supported on continuous classes.
The Borel inverse of the continuous-class embedding then constructs the
stationary law lift and transfers ergodicity. The continuity result cited
after appropriate initialization at `lm:SHE-MC` is the accepted
`exists_continuous_state_path_law` theorem. -/
theorem stationary_quotient_lift_continuous
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν]
    (hν : is_ergodic_tuple_initial M.probability S (singletonClassLaw ν))
    (hne : ν ≠ Measure.dirac cemeteryClass) :
    ν continuousClasses = 1 ∧
      ∃ μ : Measure AppendixCExtension.State, IsProbabilityMeasure μ ∧
        Measure.map continuousStateClass μ = ν ∧
        AppendixCExtension.is_ergodic_initial M μ := by
  let := M.isProbability
  obtain ⟨Q, hQ, hshift, hforward, herg⟩ := hν
  let := hQ
  let F : (ℝ → RadonTuple 1) → (ℝ≥0 → AppendixD.RadonQuotient) := fun p t => p t 0
  have hforwardClass : Measure.map F Q = quotientPathLaw M.probability ν S := by
    let R : (ℝ → RadonTuple 1) → (ℝ≥0 → RadonTuple 1) := fun p t => p t
    let E : (ℝ≥0 → RadonTuple 1) → (ℝ≥0 → AppendixD.RadonQuotient) := fun p t => p t 0
    have hR : Measurable R := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    have hE : Measurable E := Measurable.of_eval fun t =>
      (measurable_pi_apply 0).comp (measurable_pi_apply t)
    change Measure.map (E ∘ R) Q = _
    rw [← Measure.map_map hE hR, hforward]
    exact map_singleton_forward M.probability S hSm ν
  obtain ⟨hc, hmarginal⟩ := stationary_continuous_support M S hS hSm ν Q hshift herg hforwardClass hne
  refine ⟨hc, ?_⟩
  -- Invert the Borel embedding on its conull range.
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace State := normalized_profile_polish.1
  let e := continuousStateClass
  have he : MeasurableEmbedding e :=
    continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
  have hrange : ∀ᵐ q ∂ν, q ∈ Set.range e :=
    (mem_ae_iff_prob_eq_one he.measurableSet_range).mpr hc
  obtain ⟨_, f, _⟩ := hrange.exists
  let : Nonempty State := ⟨f⟩
  let d := he.invFun
  have hd : Measurable d := he.measurable_invFun
  have hde : Function.LeftInverse d e := he.leftInverse_invFun
  let μ := Measure.map d ν
  have hμ : IsProbabilityMeasure μ := inferInstance
  let := hμ
  have hlift : Measure.map e μ = ν := by
    have hsection : e ∘ d =ᵐ[ν] id := by
      filter_upwards [hrange] with q hq
      obtain ⟨f, rfl⟩ := hq
      exact congrArg e (hde f)
    rw [Measure.map_map he.measurable hd, Measure.map_congr hsection, Measure.map_id]
  refine ⟨μ, hμ, hlift, ?_⟩
  -- Compare the independent regular sample and lifted state with the original product.
  let := (sample_probability_provider M).2.1
  let b : Sample M × State → Ω × AppendixD.RadonQuotient := Prod.map Subtype.val e
  have hb : Measurable b := measurable_subtype_coe.prodMap he.measurable
  have hpair : Measure.map b ((sampleProbability M).prod μ) = M.probability.prod ν := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe he.measurable,
      (sample_probability_provider M).2.2.1, hlift]
  let U : Sample M × State → (Set.Ici (0 : ℝ) → State) :=
    fun z t => sols M 0 t z.1 z.2
  have hU : Measurable U := Measurable.of_eval ((readouts_measurable_provider M).1 0).2
  let G : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun z t => S z.1 ⟨(0, t), t.2⟩ z.2
  have hG : Measurable G := Measurable.of_eval fun t => hSm ⟨(0, t), t.2⟩
  let D : (ℝ≥0 → AppendixD.RadonQuotient) → (Set.Ici (0 : ℝ) → State) :=
    fun p t => d (p ⟨t, t.2⟩)
  have hD : Measurable D := Measurable.of_eval fun t => hd.comp (measurable_pi_apply (⟨t, t.2⟩ : ℝ≥0))
  -- The accepted continuous-slice identity identifies each forward state
  -- with the decoded quotient trajectory under the same initial state.
  have hprocess : D ∘ G ∘ b = U := by
    funext z t
    have heq : S z.1.1 ⟨(0, t), t.2⟩ (e z.2) = e (U z t) :=
      (hS z.1.1 _ _ _).mp ((continuous_slice_evolution_provider M z.1 0 t z.2 _).mpr rfl)
    change d (S z.1.1 ⟨(0, t), t.2⟩ (e z.2)) = U z t
    rw [heq, hde _]
  have hforwardLift : Measure.map D (quotientPathLaw M.probability ν S) =
      forwardStateLaw M μ := by
    change Measure.map D (Measure.map G (M.probability.prod ν)) =
      Measure.map U ((sampleProbability M).prod μ)
    rw [← hpair, Measure.map_map hG hb, Measure.map_map hD (hG.comp hb), hprocess]
  -- Decode the full two-sided path coordinatewise and retain all real shifts.
  let L : (ℝ → RadonTuple 1) → (ℝ → State) := fun p t => d (p t 0)
  have hL : Measurable L := Measurable.of_eval fun t =>
    hd.comp ((measurable_pi_apply 0).comp (measurable_pi_apply t))
  let Q' := Measure.map L Q
  have hQ' : IsProbabilityMeasure Q' := inferInstance
  let E : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
  have hE : Measurable E := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have hF : Measurable F := Measurable.of_eval fun t =>
    (measurable_pi_apply 0).comp (measurable_pi_apply (t : ℝ))
  have hQforward : Measure.map E Q' = forwardStateLaw M μ := by
    change Measure.map E (Measure.map L Q) = _
    rw [Measure.map_map hE hL, show E ∘ L = D ∘ F from rfl,
      ← Measure.map_map hD hF, hforwardClass, hforwardLift]
  have hQshift (r : ℝ) : Measure.map (stateShift r) Q' = Q' := by
    have hstate : Measurable (stateShift r) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    have htuple : Measurable (tupleTimeShift (X := RadonTuple 1) r) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    change Measure.map (stateShift r) (Measure.map L Q) = Measure.map L Q
    rw [Measure.map_map hstate hL, show stateShift r ∘ L = L ∘ tupleTimeShift r from rfl,
      ← Measure.map_map hL htuple, hshift]
  refine ⟨?_, Q', hQ', hQshift, hQforward, ?_⟩
  · -- The forward marginals of the lift agree with its initial state law.
    intro t ht
    have hq' (r : ℝ) : Measure.map (fun p : ℝ → State => p r) Q' = μ := by
      change Measure.map (fun p : ℝ → State => p r) (Measure.map L Q) = _
      rw [Measure.map_map (measurable_pi_apply r) hL]
      change Measure.map (d ∘ fun p : ℝ → RadonTuple 1 => p r 0) Q = _
      rw [← Measure.map_map hd ((measurable_pi_apply 0).comp (measurable_pi_apply r)),
        hmarginal r]
    let t₀ : Set.Ici (0 : ℝ) := ⟨t, ht⟩
    have htLaw := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p t₀)) hQforward
    change Measure.map _ (Measure.map E Q') =
      Measure.map _ (Measure.map U ((sampleProbability M).prod μ)) at htLaw
    rw [Measure.map_map (measurable_pi_apply t₀) hE,
      Measure.map_map (measurable_pi_apply t₀) hU] at htLaw
    change Measure.map (fun p : ℝ → State => p t) Q' = _ at htLaw
    exact htLaw.symm.trans (hq' t)
  · -- Invariant events pull back through the shift-equivariant decoder.
    intro A hA hInv
    have hpre : MeasurableSet (L ⁻¹' A) := hL hA
    have hInv' (r : ℝ) : ∀ᵐ p ∂Q, tupleTimeShift r p ∈ L ⁻¹' A ↔ p ∈ L ⁻¹' A := by
      have hmeas : Measurable (stateShift r) :=
        Measurable.of_eval fun t => measurable_pi_apply (t + r)
      have hB : MeasurableSet {p | stateShift r p ∈ A ↔ p ∈ A} := by
        exact (hA.preimage hmeas).iff hA
      exact (mem_ae_map_iff hL.aemeasurable hB).mp (hInv r)
    change (Measure.map L Q) A = 0 ∨ (Measure.map L Q) A = 1
    rw [Measure.map_apply hL hA]
    exact herg (L ⁻¹' A) hpre hInv'

end KPZErgodicity

end
