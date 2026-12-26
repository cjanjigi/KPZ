module

public import PathLaws.Provider.KS.TiltedShockLaw.TiltedShockStationaryAux
public import PathLaws.Frozen.KS.QueueLaw.IsPhysicalSolutionAtZero
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaExpectedAverageBorel
public import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Map
public import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Probability
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaProbability
public import PathLaws.Frozen.KS.Spaces.PinnedClosed
public import PathLaws.Frozen.KS.GeometryEvolution.XPreservedAe
public import PathLaws.Frozen.KS.GeometryEvolution.MixtureEvolvesAe
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionAddConstant
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
public import PathLaws.Frozen.KS.ShockCenter.ShockCenterEvolutionIdentDistrib
public import PathLaws.Frozen.KS.PairAttraction.JointStationarity
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.MeasurableNoiseSigmaFutureNoise
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

local notation "Pair" => (HeightProfile × HeightProfile)
local notation "PinnedPair" => (HeightState × HeightState)
local notation "FutureGreen" => C(BrownianFutureGreenDomain 0, ℝ)

local instance : LocallyCompactSpace ↥strictTimeOrderedQuadruples :=
  (show IsOpen strictTimeOrderedQuadruples from
    isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace

local instance : LocallyCompactSpace (BrownianFutureGreenDomain 0) :=
  (show IsClosed {p : ↥strictTimeOrderedQuadruples | 0 ≤ p.1.1} from
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

private def evolvePair (H : PhysicalHeightEvolution) (p : Pair) (t : Ici (0 : ℝ)) : Pair :=
  (H (p.1, ⟨(0, t.1), t.2⟩), H (p.2, ⟨(0, t.1), t.2⟩))

private def unpin (p : PinnedPair) : Pair := (p.1.1, p.2.1)

private theorem measurable_unpin : Measurable unpin :=
  (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)

private theorem physical_at_zero_eq (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (f : HeightProfile)
    (h : Ici (0 : ℝ) → HeightProfile) (hh : is_physical_solution_at_zero z f h)
    (t : Ici (0 : ℝ)) :
    h t = H (f, ⟨(0, t.1), t.2⟩) := by
  obtain ⟨t, ht⟩ := t
  rcases ht.eq_or_lt with rfl | ht
  · exact hh.1.trans (hH.1 f 0).symm
  · apply Subtype.ext
    funext x
    exact (hh.2 t ht x).2.2.trans (hH.2.1 f 0 t ht x).2.2.symm

private theorem evolve_offset (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hz : HasUniquePhysicalEvolution z) (hH : is_physical_evolution z H)
    (p : Pair) (t : Ici (0 : ℝ)) (ζ : ℝ) :
    evolvePair H (p.1, addHeightConstant p.2 (-ζ)) t =
      ((evolvePair H p t).1, addHeightConstant (evolvePair H p t).2 (-ζ)) := by
  have he := (physicalEvolution_characterization_of_unique z hz).2 H hH
  subst H
  exact Prod.ext rfl (physicalEvolution_add_constant z hz _ _ _ _ t.2)

private noncomputable def centerReadout (θ : Ioi (0 : ℝ)) (p₀ : X0 θ)
    (r : X θ ⊕ Unit) : X0 θ :=
  r.elim (fun p => pinPair θ (shockZero θ p.1 p.2) p) (fun _ => p₀)

private theorem measurable_centerReadout (θ : Ioi (0 : ℝ)) (p₀ : X0 θ) :
    Measurable (centerReadout θ p₀) :=
  Measurable.sumElim (measurable_pinShock θ) measurable_const

private def originReadout (θ : Ioi (0 : ℝ)) (p₀ : X0 θ) (r : X θ ⊕ Unit) : X0 θ :=
  r.elim (pinPair θ 0) (fun _ => p₀)

/-- Apply S, `lem:idempotence` to the offset pair, then express its evolved shock
center using the pair pinned at zero and the displacement in KS-E17. -/
private theorem offset_test_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Ioi (0 : ℝ)) (H : Ω → PhysicalHeightEvolution)
    (u : Ω → X0 θ) (mu : Measurable u)
    (hu : IndepFun u (KPZInvariance.futureNoise W 0) P)
    (t : ℝ) (ht : 0 < t) (R : Pair × FutureGreen → X θ ⊕ Unit)
    (hreg : ∀ᵐ ω ∂P, (∃ _ : HasUniquePhysicalEvolution (Z ω),
      is_physical_evolution (Z ω) (H ω)) ∧
      ∀ p : X θ, ∃ hq, R (p.1, brownianFutureGreen (Z ω) 0) =
        Sum.inl ⟨evolvePair (H ω) p.1 ⟨t, ht.le⟩, hq⟩)
    (p₀ : X0 θ) (ζ : ℝ) :
    let read (ω : Ω) (p : X0 θ) := R (p.1, brownianFutureGreen (Z ω) 0)
    IdentDistrib
      (fun ω => X0.toHeightPair (centerReadout θ p₀ (read ω (shockCenterAtGap θ (u ω) ζ))))
      (fun ω => X0.toHeightPair (shockCenterAtGap θ (originReadout θ p₀ (read ω (u ω)))
        (ζ - (read ω (u ω)).elim (fun p => p.1.2.1 0 - p.1.1.1 0) (fun _ => 0)))) P P := by
  let T : Ici (0 : ℝ) := ⟨t, ht.le⟩
  let input (p : X0 θ) := (p.1.1, addHeightConstant p.1.2 (-ζ))
  let initial := input ∘ u
  have mi : Measurable input :=
    (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_addHeightConstant (-ζ)).comp (measurable_snd.comp measurable_subtype_coe))
  have hi (ω : Ω) : initial ω ∈ X θ := (shockCenterAtGap_spec θ (u ω) ζ).choose
  have hiSh (ω : Ω) :
      (shockCenterAtGap θ (u ω) ζ).1 = shockCenter θ (initial ω) (hi ω) :=
    (shockCenterAtGap_spec θ (u ω) ζ).choose_spec.2.2
  have hsol : ∀ᵐ ω ∂P, ∃ H' : PhysicalHeightEvolution, is_physical_evolution (Z ω) H' ∧
      ∀ hf : initial ω ∈ X θ,
        isPhysicalPairFrom H' (initial ω) (evolvePair (H ω) (initial ω)) ∧
        isPhysicalPairFrom H' (shockCenter θ (initial ω) hf)
          (evolvePair (H ω) (shockCenterAtGap θ (u ω) ζ).1) := by
    filter_upwards [hreg] with ω h
    exact ⟨H ω, h.1.choose_spec, fun _ => ⟨fun _ => rfl, fun _ => by rw [hiSh ω]; rfl⟩⟩
  -- The sealed idempotence law compares the two starts at this fixed gap level.
  obtain ⟨v, vSh, hv, hIdent⟩ := shockCenter_evolution_identDistrib P W hW Z hZ θ
    initial (mi.comp mu).aemeasurable (Eventually.of_forall hi)
    (indep_of_indep_of_le_left hu (mi.comp (comap_measurable u)).comap_le)
    (fun ω => evolvePair (H ω) (initial ω))
    (fun ω => evolvePair (H ω) (shockCenterAtGap θ (u ω) ζ).1) hsol t ht
  dsimp only
  refine (IdentDistrib.of_ae_eq hIdent.aemeasurable_snd ?_).symm.trans
    (hIdent.symm.trans (IdentDistrib.of_ae_eq hIdent.aemeasurable_fst ?_))
  · filter_upwards [hreg, hv] with ω hr h
    obtain ⟨hq, he⟩ := hr.2 ⟨_, (shockCenterAtGap θ (u ω) ζ).2.1⟩
    rw [he]
    exact representsShockCenter_eq θ ⟨_, hq⟩ _ h.2
  · filter_upwards [hreg, hv] with ω hr h
    obtain ⟨hp, he⟩ := hr.2 ⟨(u ω).1, (u ω).2.1⟩
    let p : X θ := ⟨evolvePair (H ω) (u ω).1 T, hp⟩
    -- Moving the offset through evolution changes the level by the gap at zero.
    have hshift := evolve_offset (Z ω) (H ω) hr.1.choose hr.1.choose_spec (u ω).1 T ζ
    obtain ⟨hq, hqv⟩ := h.1
    let q : X θ := ⟨evolvePair (H ω) (initial ω) T, hq⟩
    let q' : X θ := ⟨(p.1.1, addHeightConstant p.1.2 (-ζ)), offset_mem_X θ p ζ⟩
    have hqq : q = q' := Subtype.ext hshift
    rw [representsShockCenter_eq θ q (v ω) ⟨hq, hqv⟩, hqq, he]
    change X0.toHeightPair (pinPair θ (shockZero θ q'.1 q'.2) q') =
      X0.toHeightPair (shockCenterAtGap θ (pinPair θ 0 p) (ζ - (p.1.2.1 0 - p.1.1.1 0)))
    rw [pinShock_offset θ p ζ q'.2]

/-- The two applications of S, `lem:nuhatexpectation`, identify the product law
after the test identities from idempotence and ordinary stationarity. -/
private theorem averaged_test_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ioi (0 : ℝ)) (center origin : Ω × X0 θ → X0 θ)
    (d : Ω × X0 θ → ℝ) (mc : Measurable center) (mo : Measurable origin) (md : Measurable d)
    (hOrigin : HasLaw origin (nuThetaOnX0 θ) (P.prod (nuThetaOnX0 θ)))
    (hIdent : ∀ ζ : ℝ, IdentDistrib
      (fun a : Ω × X0 θ => X0.toHeightPair (center (a.1, shockCenterAtGap θ a.2 ζ)))
      (fun a => X0.toHeightPair (shockCenterAtGap θ (origin a) (ζ - d a)))
      (P.prod (nuThetaOnX0 θ)) (P.prod (nuThetaOnX0 θ)))
    (test : PinnedPair → ℝ) (mt : Measurable test) (C : ℝ) (hBound : ∀ q, ‖test q‖ ≤ C) :
    (∫ a, test (X0.toHeightPair (center a)) ∂P.prod (nuHatThetaOnX0 θ)) =
      ∫ p : X0 θ, test (X0.toHeightPair p) ∂nuHatThetaOnX0 θ := by
  let μ := nuThetaOnX0 θ
  let μhat := nuHatThetaOnX0 θ
  let : IsProbabilityMeasure μ := (lawsOnX0_probability θ).1
  let : IsProbabilityMeasure μhat := (lawsOnX0_probability θ).2
  let Q := P.prod μ
  let f (p : X0 θ) := test (X0.toHeightPair p)
  have mf : Measurable f := mt.comp (X0_toHeightPair_embedding θ).measurable
  have hf (p : X0 θ) : ‖f p‖ ≤ C := hBound _
  let E (p : X0 θ) := ∫ ω, f (center (ω, p)) ∂P
  have mE : Measurable E :=
    (mf.comp (mc.comp measurable_swap)).stronglyMeasurable.integral_prod_right'.measurable
  have hE (p : X0 θ) : ‖E p‖ ≤ C :=
    by simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (C := C) (Eventually.of_forall
        fun ω => hf (center (ω, p))))
  have bounded {k : X0 θ → ℝ} (hk : ∀ p, ‖k p‖ ≤ C) :
      Bornology.IsBounded (range k) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨p, rfl⟩; exact hk p⟩
  let g (a : ℝ × (Ω × X0 θ)) := f (shockCenterAtGap θ (origin a.2) a.1)
  let evolvedAverage (L : ℝ) := ⨍ ζ in 0..L, ∫ p, E (shockCenterAtGap θ p ζ) ∂μ
  let displacedAverage (L : ℝ) := ⨍ ζ in 0..L, ∫ a, g (ζ - d a, a) ∂Q
  let undisplacedAverage (L : ℝ) := ⨍ ζ in 0..L, ∫ a, g (ζ, a) ∂Q
  let initialAverage (L : ℝ) := ⨍ ζ in 0..L, ∫ p, f (shockCenterAtGap θ p ζ) ∂μ
  -- The bounded-Borel averaging formula gives the tilted limit of the evolved average.
  have hEvolvedLimit : Tendsto evolvedAverage atTop (𝓝 (∫ p, E p ∂μhat)) :=
    (nuHatTheta_expected_average_borel θ E mE (bounded hE)).2.2.2
  have mArgs : Measurable (fun a : ℝ × (Ω × X0 θ) => (origin a.2, a.1)) :=
    Measurable.prodMk (mo.comp (measurable_snd : Measurable
      (Prod.snd : ℝ × (Ω × X0 θ) → Ω × X0 θ))) measurable_fst
  have mSC : Measurable (fun a : ℝ × (Ω × X0 θ) => shockCenterAtGap θ (origin a.2) a.1) := by
    change Measurable ((fun p : X0 θ × ℝ => shockCenterAtGap θ p.1 p.2) ∘
      (fun a : ℝ × (Ω × X0 θ) => (origin a.2, a.1)))
    exact (measurable_shockCenterAtGap θ).comp mArgs
  have mg : Measurable g := by
    change Measurable (f ∘ (fun a : ℝ × (Ω × X0 θ) => shockCenterAtGap θ (origin a.2) a.1))
    exact mf.comp mSC
  -- Idempotence exchanges centered and vertically offset starts at fixed ζ.
  have hIdem (ζ : ℝ) : (∫ p, E (shockCenterAtGap θ p ζ) ∂μ) =
      ∫ a, g (ζ - d a, a) ∂Q := by
    have mζ := (measurable_shockCenterAtGap θ).comp
      (measurable_snd.prodMk (measurable_const (a := ζ)) :
        Measurable (fun a : Ω × X0 θ => (a.2, ζ)))
    have hInt : Integrable (fun a : Ω × X0 θ => f (center (a.1, shockCenterAtGap θ a.2 ζ))) Q :=
      Integrable.of_bound (mf.comp (mc.comp (measurable_fst.prodMk mζ))).aestronglyMeasurable
        C (Eventually.of_forall fun _ => hf _)
    calc
      _ = ∫ a : Ω × X0 θ, f (center (a.1, shockCenterAtGap θ a.2 ζ)) ∂Q :=
        (integral_prod_symm _ hInt).symm
      _ = _ := ((hIdent ζ).comp mt).integral_eq
  -- Integrating the fixed-level identity gives the displaced average.
  have hDisplacedAverage (L : ℝ) : evolvedAverage L = displacedAverage L := by
    simp only [evolvedAverage, displacedAverage, hIdem]
  -- KS-E17 removes the displacement in the limit.
  have hWindowError :
      Tendsto (fun L => displacedAverage L - undisplacedAverage L) atTop (𝓝 0) :=
    tendsto_window_error Q g d mg md C (fun _ => hf _)
  -- Joint stationarity replaces the evolved pair pinned at zero by its initial law.
  have hReplace (ζ : ℝ) : (∫ a, g (ζ, a) ∂Q) =
      ∫ p, f (shockCenterAtGap θ p ζ) ∂μ :=
    hOrigin.integral_comp (mf.comp ((measurable_shockCenterAtGap θ).comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hUndisplacedAverage (L : ℝ) : undisplacedAverage L = initialAverage L := by
    simp only [undisplacedAverage, initialAverage, hReplace]
  -- The two identities give the evolved-to-initial difference the same vanishing error.
  have hAverageDifference :
      Tendsto (fun L => evolvedAverage L - initialAverage L) atTop (𝓝 0) :=
    hWindowError.congr' (Eventually.of_forall fun L =>
      congrArg₂ (· - ·) (hDisplacedAverage L).symm (hUndisplacedAverage L))
  -- Apply the averaging formula again to the initial test and identify the tilted limits.
  have hInitialLimit : Tendsto initialAverage atTop (𝓝 (∫ p, f p ∂μhat)) :=
    (nuHatTheta_expected_average_borel θ f mf (bounded hf)).2.2.2
  have hEq := tendsto_nhds_unique (hEvolvedLimit.sub hInitialLimit) hAverageDifference
  have hAvg : (∫ p, E p ∂μhat) = ∫ p, f p ∂μhat := sub_eq_zero.mp hEq
  have hInt : Integrable (fun a : Ω × X0 θ => f (center a)) (P.prod μhat) :=
    Integrable.of_bound (mf.comp mc).aestronglyMeasurable C (Eventually.of_forall fun _ => hf _)
  exact (integral_prod_symm _ hInt).trans hAvg

/-- Bounded continuous tests determine the pinned pair law in S, `thm:nuhat`. -/
private theorem hasLaw_of_averaging
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ioi (0 : ℝ)) (center origin : Ω × X0 θ → X0 θ)
    (d : Ω × X0 θ → ℝ) (mc : Measurable center) (mo : Measurable origin) (md : Measurable d)
    (hOrigin : HasLaw origin (nuThetaOnX0 θ) (P.prod (nuThetaOnX0 θ)))
    (hIdent : ∀ ζ : ℝ, IdentDistrib
      (fun a : Ω × X0 θ => X0.toHeightPair (center (a.1, shockCenterAtGap θ a.2 ζ)))
      (fun a => X0.toHeightPair (shockCenterAtGap θ (origin a) (ζ - d a)))
      (P.prod (nuThetaOnX0 θ)) (P.prod (nuThetaOnX0 θ))) :
    HasLaw (X0.toHeightPair ∘ center) (nuHatTheta θ) (P.prod (nuHatThetaOnX0 θ)) := by
  let μhat := nuHatThetaOnX0 θ
  let : IsProbabilityMeasure μhat := (lawsOnX0_probability θ).2
  -- Identify the integrals on both sides against a bounded continuous test.
  let out := X0.toHeightPair ∘ center
  have mout : Measurable out := (X0_toHeightPair_embedding θ).measurable.comp mc
  refine ⟨mout.aemeasurable, ?_⟩
  let : IsProbabilityMeasure (nuHatTheta θ) := (nuHatTheta_probability θ).1
  let : PolishSpace HeightProfile := ckpz_topology_polish.2
  have hclosed : IsClosed {h : HeightProfile | h.1 0 = 0} := by
    convert pinned_closed using 1
    ext h
    exact (mem_pinned_iff h).symm
  let : PolishSpace HeightState := hclosed.polishSpace
  have hFin : IsFiniteMeasure ((P.prod μhat).map out) :=
    (hasLaw_map mout.aemeasurable).isFiniteMeasure_iff.mp inferInstance
  have hFinHat : IsFiniteMeasure (nuHatTheta θ) := inferInstance
  apply congrArg (fun m : FiniteMeasure PinnedPair => (m : Measure PinnedPair))
    (FiniteMeasure.ext_of_forall_integral_eq (μ := ⟨(P.prod μhat).map out, hFin⟩)
      (ν := ⟨nuHatTheta θ, hFinHat⟩) ?_)
  intro test
  let f (p : X0 θ) := test (X0.toHeightPair p)
  let C : ℝ := ‖test‖
  have hAvg := (averaged_test_identity P θ center origin d mc mo md hOrigin hIdent
    test test.continuous.measurable C (BoundedContinuousFunction.norm_coe_le_norm test))
  change (∫ q, test q ∂(P.prod μhat).map out) = ∫ q, test q ∂nuHatTheta θ
  calc
    _ = ∫ a, f (center a) ∂P.prod μhat :=
      integral_map mout.aemeasurable test.continuous.measurable.aestronglyMeasurable
    _ = ∫ p, f p ∂μhat := hAvg
    _ = _ := (show HasLaw (X0.toHeightPair (θ := θ)) (nuHatTheta θ) μhat from
      ⟨(X0_toHeightPair_embedding θ).measurable.aemeasurable, (lawsOnX0_map θ).2⟩).integral_comp
        test.continuous.measurable.aestronglyMeasurable

/-- The shock-frame averaging in S, `thm:nuhat`, at positive time on the
independent product realization. The measurable readout is evaluated on the
common physical event for all initial pairs. -/
private theorem stationary_on_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Ioi (0 : ℝ)) (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, ∃ _ : HasUniquePhysicalEvolution (Z ω),
      is_physical_evolution (Z ω) (H ω) ∧
      ∀ p : X θ, ∀ t : Ici (0 : ℝ), evolvePair (H ω) p.1 t ∈ X θ)
    (t : ℝ) (ht : 0 < t)
    (R : Pair × FutureGreen → X θ ⊕ Unit) (mR : Measurable R)
    (hR : ∀ᵐ ω ∂P, ∀ p : X θ, ∃ hq,
      R (p.1, brownianFutureGreen (Z ω) 0) =
        Sum.inl ⟨evolvePair (H ω) p.1 ⟨t, ht.le⟩, hq⟩)
    (p₀ : X0 θ) :
    let center := fun a : Ω × X0 θ =>
      centerReadout θ p₀ (R (a.2.1, brownianFutureGreen (Z a.1) 0))
    HasLaw (X0.toHeightPair ∘ center) (nuHatTheta θ) (P.prod (nuHatThetaOnX0 θ)) := by
  classical
  let μ := nuThetaOnX0 θ
  let : IsProbabilityMeasure μ := (lawsOnX0_probability θ).1
  let Q := P.prod μ
  let T : Ici (0 : ℝ) := ⟨t, ht.le⟩
  let G (ω : Ω) := brownianFutureGreen (Z ω) 0
  have mG : Measurable G := (measurable_futureGreen_noiseSigma P W Z hZ 0).mono
    (noiseSigma_le P W hW.1 _ _ _) le_rfl
  let U (a : Ω × X0 θ) := R (a.2.1, G a.1)
  have mU : Measurable U := mR.comp
    ((measurable_subtype_coe.comp measurable_snd).prodMk (mG.comp measurable_fst))
  let center (a : Ω × X0 θ) := centerReadout θ p₀ (U a)
  have mc : Measurable center := (measurable_centerReadout θ p₀).comp mU
  let origin (a : Ω × X0 θ) := originReadout θ p₀ (U a)
  have mo : Measurable origin :=
    (Measurable.sumElim ((measurable_pinPair θ).comp (measurable_const.prodMk
      measurable_id)) measurable_const).comp mU
  let d (a : Ω × X0 θ) :=
    (U a).elim (fun p => p.1.2.1 0 - p.1.1.1 0) (fun _ => 0)
  have md : Measurable d :=
    (Measurable.sumElim (measurable_originGap θ) measurable_const).comp mU
  have hQ : ∀ᵐ a ∂Q, (∃ _ : HasUniquePhysicalEvolution (Z a.1),
      is_physical_evolution (Z a.1) (H a.1) ∧
      ∀ p : X θ, ∀ t : Ici (0 : ℝ), evolvePair (H a.1) p.1 t ∈ X θ) ∧
      ∀ p : X θ, ∃ hq, R (p.1, G a.1) = Sum.inl ⟨evolvePair (H a.1) p.1 T, hq⟩ :=
    (measurePreserving_fst (μ := P) (ν := μ)).quasiMeasurePreserving.ae (hH.and hR)
  let W' : SpaceTimeNoise (Ω × X0 θ) := fun f a => W f a.1
  let Z' : NormalizedGreenField (Ω × X0 θ) := fun a => Z a.1
  have hw' : IsWhiteNoise Q W' := isWhiteNoise_comp_measurePreserving measurePreserving_fst hW
  have hz' : IsNormalizedGreenField Q W' Z' := isNormalizedGreenField_prod_fst μ hZ
  have hind : Indep (MeasurableSpace.comap (Prod.snd : Ω × X0 θ → X0 θ) inferInstance)
      (noiseSigma Q W' 0 ⊤ (EReal.coe_lt_top 0)) Q := by
    have hp : IndepFun (Prod.snd : Ω × X0 θ → X0 θ) Prod.fst Q :=
      (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
    refine indep_of_indep_of_le_right (indep_sup_nullSigmaAlgebra_right Q hp) ?_
    unfold noiseSigma
    exact sup_le_sup (iSup₂_le fun f _ =>
      ((hW.1 f).comp (comap_measurable Prod.fst)).comap_le) le_rfl
  -- KS-E18 replaces the evolved pair pinned at zero by the initial pair law.
  have hInit : HasLaw (fun a : Ω × X0 θ => X0.toHeightPair a.2) (nuTheta θ) Q :=
    (show HasLaw (X0.toHeightPair (θ := θ)) (nuTheta θ) μ from
      ⟨(X0_toHeightPair_embedding θ).measurable.aemeasurable, (lawsOnX0_map θ).1⟩).fun_comp
        (measurePreserving_snd (μ := P) (ν := μ)).hasLaw
  have hPinned := joint_stationarity θ Q W' hw' Z' hz' (H ∘ Prod.fst)
    (hQ.mono fun _ h => h.1.choose_spec.1) 0 _ hInit
    (indep_of_indep_of_le_left hind
      ((X0_toHeightPair_embedding θ).measurable.comp (comap_measurable Prod.snd)).comap_le) t ht
  have hOriginAmbient : HasLaw (X0.toHeightPair ∘ origin) (nuTheta θ) Q := by
    refine hPinned.congr ?_
    filter_upwards [hQ] with a ha
    obtain ⟨_, he⟩ := ha.2 ⟨a.2.1, a.2.2.1⟩
    change X0.toHeightPair ((U a).elim (pinPair θ 0) (fun _ => p₀)) = _
    rw [show U a = _ from he]
    rfl
  have hOrigin : HasLaw origin μ Q := by
    refine ⟨mo.aemeasurable, (X0_toHeightPair_embedding θ).map_injective ?_⟩
    rw [Measure.map_map (X0_toHeightPair_embedding θ).measurable mo, hOriginAmbient.map_eq]
    exact (lawsOnX0_map θ).1.symm
  refine hasLaw_of_averaging P θ center origin d mc mo md hOrigin ?_
  intro ζ
  exact offset_test_identDistrib Q W' hw' Z' hz' θ (H ∘ Prod.fst)
    Prod.snd measurable_snd
    (indep_of_indep_of_le_right hind
      (KPZInvariance.measurable_noiseSigma_futureNoise Q W' 0).comap_le)
    t ht R (hQ.mono fun _ h =>
      ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩) p₀ ζ

/-- Shock-frame stationarity for CDRP (S, Theorem 1.8, `thm:nuhat`, KS-E4–E6 and
KS-E16–E18). The ordered pair has a unique crossing on a common physical event.
The independent product law and bounded-Borel averaging identify the
shock-centered pair law. The crossing makes the log-sum commute with centering. -/
theorem tilted_shock_stationary_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (F : Ω → HeightState × HeightState) (hF : HasLaw F (nuHatTheta θ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (0 : EReal) ⊤ (EReal.coe_lt_top 0)) P)
    (hMinus hPlus hV : Ω → Ici (0 : ℝ) → HeightProfile)
    (hh : ∀ᵐ ω ∂P,
      is_physical_solution_at_zero (Z ω) (F ω).1.1 (hMinus ω) ∧
      is_physical_solution_at_zero (Z ω) (F ω).2.1 (hPlus ω) ∧
      is_physical_solution_at_zero (Z ω) (mixingV (F ω).1.1 (F ω).2.1) (hV ω)) :
    ∃ b : Ici (0 : ℝ) → Ω → ℝ,
      (∀ t, AEMeasurable (b t) P) ∧
      (∀ᵐ ω ∂P, ∀ t, isShockCrossing (hMinus ω t) (hPlus ω t) (b t ω)) ∧
      ∀ t,
        let centerMinus := fun ω => spatialCenterPinned (b t ω) (hMinus ω t)
        let centerPlus := fun ω => spatialCenterPinned (b t ω) (hPlus ω t)
        HasLaw (fun ω => (centerMinus ω, centerPlus ω)) (nuHatTheta θ) P ∧
        HasLaw (fun ω => (centerMinus ω, centerPlus ω, spatialCenterPinned (b t ω) (hV ω t)))
          ((nuHatTheta θ).map shockTriple) P := by
  classical
  let μhat := nuHatThetaOnX0 θ
  let : IsProbabilityMeasure μhat := (lawsOnX0_probability θ).2
  let toPair := X0.toHeightPair (θ := θ)
  have me : MeasurableEmbedding toPair := X0_toHeightPair_embedding θ
  have hmap : HasLaw toPair (nuHatTheta θ) μhat :=
    ⟨me.measurable.aemeasurable, (lawsOnX0_map θ).2⟩
  have hpF : ∀ᵐ ω ∂P, F ω ∈ range toPair :=
    (hF.ae_iff (measurableSet_setOfPred.mp me.measurableSet_range)).mpr
      ((hmap.ae_iff (measurableSet_setOfPred.mp me.measurableSet_range)).mp
        (Eventually.of_forall fun p => mem_range_self p))
  obtain ⟨ω₀, hω₀⟩ := hpF.exists
  obtain ⟨p₀, _⟩ := hω₀
  -- Choose the shared physical evolution and preserve order on one event for all times.
  let H (ω : Ω) : PhysicalHeightEvolution :=
    if hz : HasUniquePhysicalEvolution (Z ω) then physicalEvolution (Z ω) hz else Prod.fst
  have hH : ∀ᵐ ω ∂P, ∃ _ : HasUniquePhysicalEvolution (Z ω),
      is_physical_evolution (Z ω) (H ω) ∧
      ∀ p : X θ, ∀ t : Ici (0 : ℝ), evolvePair (H ω) p.1 t ∈ X θ := by
    filter_upwards [GeometryEvolution.X_preserved_ae P W hW Z hZ θ] with ω h
    obtain ⟨hz, horder⟩ := h
    have he : H ω = physicalEvolution (Z ω) hz := dite_eq_left hz
    refine ⟨hz, ?_⟩
    rw [he]
    have hphys := (physicalEvolution_characterization_of_unique (Z ω) hz).1
    refine ⟨hphys, fun p ⟨t, ht⟩ => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [evolvePair, hphys.1] using p.2
    · exact horder 0 p.1 p.2 t ht
  have hMix : ∀ᵐ ω ∂P, ∀ t, hV ω t = mixingV (hMinus ω t) (hPlus ω t) := by
    filter_upwards [hH, hh, GeometryEvolution.mixture_evolves_ae P W hW Z hZ] with ω h hhω hm
    obtain ⟨_, hphys, _⟩ := h
    obtain ⟨hz, hm⟩ := hm
    have he := (physicalEvolution_characterization_of_unique (Z ω) hz).2 (H ω) hphys
    intro t
    rw [physical_at_zero_eq _ _ hphys _ _ hhω.1 t,
      physical_at_zero_eq _ _ hphys _ _ hhω.2.1 t,
      physical_at_zero_eq _ _ hphys _ _ hhω.2.2 t, he]
    exact (hm 0 (unpin (F ω)) t.1 t.2).symm
  let pair (ω : Ω) (t : Ici (0 : ℝ)) := (hMinus ω t, hPlus ω t)
  have hPair : ∀ᵐ ω ∂P, ∀ t, pair ω t = evolvePair (H ω) (unpin (F ω)) t := by
    filter_upwards [hH, hh] with ω h hhω t
    exact Prod.ext (physical_at_zero_eq _ _ h.choose_spec.1 _ _ hhω.1 t)
      (physical_at_zero_eq _ _ h.choose_spec.1 _ _ hhω.2.1 t)
  have hOrdered : ∀ᵐ ω ∂P, ∀ t, pair ω t ∈ X θ := by
    filter_upwards [hpF, hH, hPair] with ω hFω h hpair t
    obtain ⟨p, hp⟩ := hFω
    rw [hpair, ← hp]
    exact h.choose_spec.2 ⟨p.1, p.2.1⟩ t
  let b (t : Ici (0 : ℝ)) (ω : Ω) :=
    if hp : pair ω t ∈ X θ then shockZero θ (pair ω t) hp else 0
  have hb : ∀ᵐ ω ∂P, ∀ t, isShockCrossing (hMinus ω t) (hPlus ω t) (b t ω) := by
    filter_upwards [hOrdered] with ω h t
    rw [show b t ω = shockZero θ (pair ω t) (h t) from dite_eq_left (h t)]
    exact crossing_shockZero θ ⟨pair ω t, h t⟩
  let centered (t : Ici (0 : ℝ)) (ω : Ω) :=
    (spatialCenterPinned (b t ω) (hMinus ω t), spatialCenterPinned (b t ω) (hPlus ω t))
  have hFixed (t : Ici (0 : ℝ)) : AEMeasurable (b t) P ∧
      HasLaw (centered t) (nuHatTheta θ) P := by
    obtain ⟨t, ht⟩ := t
    rcases ht.eq_or_lt with rfl | ht
    · -- At time zero the two pinned initial profiles already meet at zero.
      have hZero : b ⟨0, le_rfl⟩ =ᵐ[P] (fun _ => 0) := by
        filter_upwards [hb, hh] with ω h hbω
        exact ((h ⟨0, le_rfl⟩ 0).mp (by rw [hbω.1.1, hbω.2.1.1, (F ω).1.2,
          (F ω).2.2])).symm
      refine ⟨aemeasurable_const.congr hZero.symm, hF.congr ?_⟩
      filter_upwards [hZero, hh] with ω h hhω
      change (spatialCenterPinned (b ⟨0, le_rfl⟩ ω) (hMinus ω ⟨0, le_rfl⟩),
        spatialCenterPinned (b ⟨0, le_rfl⟩ ω) (hPlus ω ⟨0, le_rfl⟩)) = F ω
      rw [h, hhω.1.1, hhω.2.1.1]
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        funext x
        change (F ω).1.1.1 (0 + x) - (F ω).1.1.1 0 = _
        rw [zero_add, (F ω).1.2, sub_zero]
      · apply Subtype.ext
        apply Subtype.ext
        funext x
        change (F ω).2.1.1 (0 + x) - (F ω).2.1.1 0 = _
        rw [zero_add, (F ω).2.2, sub_zero]
    · -- At positive time the rational convolution readout works for the same Green field
      -- on both the original space and the independent product realization.
      let T : Ici (0 : ℝ) := ⟨t, ht.le⟩
      obtain ⟨R, mR, hR⟩ := exists_evolved_pair_readout θ t ht
      have hRead : ∀ᵐ ω ∂P, ∀ p : X θ, ∃ hq,
          R (p.1, brownianFutureGreen (Z ω) 0) =
            Sum.inl ⟨evolvePair (H ω) p.1 T, hq⟩ := by
        filter_upwards [hH] with ω h p
        exact ⟨h.choose_spec.2 p T, hR (Z ω) (H ω) h.choose_spec.1 p.1 _⟩
      let G (ω : Ω) := brownianFutureGreen (Z ω) 0
      have mFuture : Measurable[noiseSigma P W (0 : EReal) ⊤ (EReal.coe_lt_top 0)] G :=
        measurable_futureGreen_noiseSigma P W Z hZ 0
      have mG : Measurable G := mFuture.mono (noiseSigma_le P W hW.1 _ _ _) le_rfl
      let read (a : PinnedPair × FutureGreen) := R (unpin a.1, a.2)
      have mread : Measurable read := mR.comp
        ((measurable_unpin.comp measurable_fst).prodMk measurable_snd)
      have hActual : ∀ᵐ ω ∂P, ∃ hp : pair ω T ∈ X θ,
          read (F ω, G ω) = Sum.inl ⟨pair ω T, hp⟩ := by
        filter_upwards [hRead, hPair, hpF, hOrdered] with ω hr hpair hf ho
        obtain ⟨p, hp⟩ := hf
        refine ⟨ho T, ?_⟩
        obtain ⟨_, he⟩ := hr ⟨unpin (F ω), by rw [← hp]; exact p.2.1⟩
        exact he.trans (congrArg Sum.inl (Subtype.ext (hpair T).symm))
      let bRead := Sum.elim (fun p : X θ => shockZero θ p.1 p.2) (fun _ : Unit => (0 : ℝ))
      have mbRead : Measurable bRead :=
        Measurable.sumElim (measurable_shockZero θ) measurable_const
      have mActual := mread.comp_aemeasurable (hF.aemeasurable.prodMk mG.aemeasurable)
      refine ⟨(mbRead.comp_aemeasurable mActual).congr ?_, ?_⟩
      · filter_upwards [hActual] with ω h
        obtain ⟨hp, hr⟩ := h
        change bRead (read (F ω, G ω)) = b T ω
        rw [hr]
        change shockZero θ (pair ω T) hp = b T ω
        exact (dite_eq_left hp).symm
      -- Independence gives equality of the joint initial-pair and future-field laws.
      have hInd : IndepFun F G P := indep_of_indep_of_le_right hIndep mFuture.comap_le
      let a (p : Ω × X0 θ) := (toPair p.2, G p.1)
      have ma : Measurable a := (me.measurable.comp measurable_snd).prodMk
        (mG.comp measurable_fst)
      have hJoint : IdentDistrib (fun ω => (F ω, G ω)) a P (P.prod μhat) := by
        refine ⟨hF.aemeasurable.prodMk mG.aemeasurable, ma.aemeasurable, ?_⟩
        rw [hInd.map_prod_eq_prod_map_map hF.aemeasurable mG.aemeasurable, hF.map_eq]
        have haInd : IndepFun (toPair ∘ (Prod.snd : Ω × X0 θ → X0 θ)) (G ∘ Prod.fst)
            (P.prod μhat) := (indepFun_prod mG me.measurable).symm
        change _ = (P.prod μhat).map (fun p => ((toPair ∘ Prod.snd) p, (G ∘ Prod.fst) p))
        rw [haInd.map_prod_eq_prod_map_map (me.measurable.comp measurable_snd).aemeasurable
          (mG.comp measurable_fst).aemeasurable,
          ← Measure.map_map me.measurable measurable_snd, ← Measure.map_map mG measurable_fst,
          measurePreserving_snd.map_eq, measurePreserving_fst.map_eq, hmap.map_eq]
      let finish := centerReadout θ p₀
      have mFinish : Measurable finish := measurable_centerReadout θ p₀
      have hLaw := stationary_on_product P W hW Z hZ θ H hH t ht R mR hRead p₀
      have hTransfer := hJoint.comp (me.measurable.comp (mFinish.comp mread))
      have hOut : HasLaw (fun ω => toPair (finish (read (F ω, G ω)))) (nuHatTheta θ) P :=
        ⟨hTransfer.aemeasurable_fst, hTransfer.map_eq.trans hLaw.map_eq⟩
      refine hOut.congr ?_
      filter_upwards [hActual] with ω h
      obtain ⟨hp, hr⟩ := h
      change centered T ω = toPair (finish (read (F ω, G ω)))
      rw [hr]
      change (spatialCenterPinned (b T ω) (hMinus ω T),
        spatialCenterPinned (b T ω) (hPlus ω T)) = _
      rw [show b T ω = shockZero θ (pair ω T) hp from dite_eq_left hp]
      rfl
  refine ⟨b, fun t => (hFixed t).1, hb, fun t => ⟨(hFixed t).2, ?_⟩⟩
  -- At the crossing both heights subtract the same constant, giving the triple law.
  refine ((hasLaw_map measurable_shockTriple.aemeasurable).fun_comp (hFixed t).2).congr ?_
  filter_upwards [hb, hMix] with ω h hm
  rw [hm t]
  exact (shockTriple_center _ _ _ ((h t (b t ω)).mpr rfl)).symm

end PathLaws.KS.TiltedShockLawLocal

end
