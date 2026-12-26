module

public import KPZHorizon.Provider.SHE.InvariantHeight.BusedriftInvariantHeightLawAux
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightErgodic
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsKpzHeightStationary
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsBusedriftTuple
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheTupleInvariantLaw
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheBusemannDensityTuple
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZHorizon.FiniteLawContinuityLimitAux
public import KPZHorizon.HorizonExistence
public import KPZHorizon.SHE.BusemannCanonicalModel
public import KPZHorizon.SHE.BusemannHorizonPathLawWired
public import KPZHorizon.SHE.StaticTupleEvolution
public import KPZHorizon.SHE.Final.HeightSlopeEvolution
public import KPZHorizon.SHE.Final.HeightTupleForwardLawWired
public import KPZHorizon.SHE.Final.HeightSlopePreservation
public import KPZHorizon.SHE.Final.HeightSimplexLaw
public import KPZHorizon.Provider.SHE.InvariantLaw.SheInvariantLawUnique
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import Mathlib.Dynamics.Ergodic.Ergodic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology NNReal

namespace KPZHorizon

universe u

set_option linter.unusedVariables false in
/-- H Theorem 1.1, `thm:Busedrift`, with KH-E1 and KH-E2. The simplex law
is the unique jointly stationary and ergodic pinned height law in the given slope class.
The proof uses `exists_kpz_height_slope_evolution` (KH-PROVE-FINAL-HEIGHT-EVOLUTION),
`exists_kpz_height_forward_path_law` (KH-PROVE-FINAL-HEIGHT-PATH-LAW),
`exp_height_static_class` (KH-PROVE-FINAL-HEIGHT-SLOPES),
`she_invariant_law_unique_provider` (KH-PROVE-FINAL-UNIQUE), and
`exists_busedrift_simplex_realization` (KH-PROVE-FINAL-HEIGHT-SIMPLEX). -/
theorem busedrift_invariant_height_law_provider_of_deps
    (h_exists_kpz_height_slope_evolution : ∀ {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
        (ZΩ : GreensCDRP.NormalizedGreenField Ω)
        (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
        (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ),
        ∃ S : KpzHeightEvolution Ω lam,
          (∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2)) ∧
          (∀ F : HeightSlopeState lam, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
            is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1))
    (h_exists_kpz_height_forward_path_law : ∀ {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
        (ZΩ : GreensCDRP.NormalizedGreenField Ω)
        (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
        (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B)
        (β : PositiveTemperature) (k : ℕ) (lam : OrderedDrifts k)
        (S : KpzHeightEvolution Ω lam.1)
        (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2))
        (hS : ∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
          is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1)
        (ν : ProbabilityMeasure (HeightSlopeState lam.1))
        (hν : is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν)),
        ∃ Q : Measure (ℝ → HeightSlopeState lam.1), IsProbabilityMeasure Q ∧
          (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
          (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) Q) ∧
          Measure.map (fun p : ℝ → HeightSlopeState lam.1 => p 0) Q = ν ∧
          Measure.map (fun p : ℝ → HeightSlopeState lam.1 => fun t : ℝ≥0 => p t) Q =
            kpzHeightPathLaw μ lam.1 S ν (Measurable.of_eval hSm))
    (h_exp_height_static_class : ∀ (β : PositiveTemperature) (lam : ℝ) (F : C(ℝ, ℝ)) (hF : height_drift_condition F lam),
        (fun x => (⟨Real.exp (β.1 * F x), Real.exp_pos _⟩ : AppendixC.PositiveReal)) ∈
          sheStaticInitialDataClass (β.1 * lam))
    (h_she_invariant_law_unique_provider : ∀ {Ω : Type u} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
        (β : PathLaws.Queues.PositiveTemperature)
        (k : ℕ) (_hk : 0 < k) (lam : Fin k → ℝ)
        (g : Ω → Fin k → ℝ → AppendixC.PositiveReal)
        (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
        (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k, g ω i ∈ sheStaticInitialDataClass (lam i))
        (hpin : ∀ᵐ ω ∂μ, ∀ i : Fin k, (g ω i 0 : ℝ) = 1)
        (hindep : Indep
          (MeasurableSpace.comap (fun ω x i => (g ω i x : ℝ)) (sheTupleFunctionSigma k))
          (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ)
        (hstat : she_tuple_invariant_law μ Z β g)
        (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W₀ (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀),
        ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
          (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
          ∀ B : HermiteSobolev.HDual → SignedCocycle,
            is_original_noise_busemann P.1 W₀ Z₀ B →
              @IdentDistrib Ω HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
                inferInstance (HermiteSobolev.completedSigma P.1) inferInstance
                G (fun ω => sheBusemannDensityTuple β lam (B ω))
                μ (HermiteSobolev.completedMeasure P.1))
    (h_exists_busedrift_simplex_realization : ∀ (β : PositiveTemperature) {k : ℕ} (lam : OrderedDrifts k)
        (μ : Measure (Fin k → PinnedPath)) (hμ : is_mu β lam μ)
        (νY : Measure (Fin k → PinnedPath)) (hνY : is_nu lam νY),
        ∃ F : (Fin k → PinnedPath) → (Fin k → PinnedPath), Measurable F ∧
          (∀ᵐ Y ∂νY, is_busedrift_tuple β Y (F Y)) ∧ Measure.map F νY = μ)
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (k : ℕ) (_hk : 0 < k) (lam : OrderedDrifts k) :
    ∃ S : KpzHeightEvolution Ω lam.1,
      (∀ t : ℝ≥0, Measurable
        (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1) ∧
      ∃ ν : ProbabilityMeasure (HeightSlopeState lam.1),
        is_kpz_height_stationary P lam.1 S ν ∧
        is_kpz_height_ergodic P lam.1 S ν ∧
        (∀ ν' : ProbabilityMeasure (HeightSlopeState lam.1),
          is_kpz_height_stationary P lam.1 S ν' →
          is_kpz_height_ergodic P lam.1 S ν' → ν' = ν) ∧
        is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν) ∧
        (∀ νY : Measure (Fin k → PinnedPath), is_nu lam νY →
          ∃ F : (Fin k → PinnedPath) → HeightSlopeState lam.1, Measurable F ∧
            (∀ᵐ Y ∂νY, is_busedrift_tuple β Y (F Y).1) ∧
            Measure.map F νY = (ν : Measure (HeightSlopeState lam.1))) ∧
        ∀ i : Fin k, PathLaws.is_two_sided_brownian_with_drift
          (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) := by
  -- Use a single measurable common-noise evolution for all the candidate laws.
  obtain ⟨S, hSm, hS⟩ := h_exists_kpz_height_slope_evolution P W hW Z hZ β k lam.1
  -- Lift the finite horizon law to the slope state using its Brownian marginals.
  obtain ⟨θ, hθ, _⟩ := kpz_horizon_law_exists_unique_provider β
  obtain ⟨m, hm, hproj⟩ := hθ.2 k lam
  let : IsProbabilityMeasure m := (mu_probability_supported_provider β lam m hm).1
  have hBm (i : Fin k) := FiniteLawContinuity.mu_coordinate_brownian β lam m hm i
  have hSlope := finite_brownian_heights_ae lam.1 m hBm
  obtain ⟨u, hu, hue⟩ := lift_height_slope_ae m lam.1 id measurable_id hSlope
  let ν : ProbabilityMeasure (HeightSlopeState lam.1) := ⟨m.map u,
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance⟩
  have hν : Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν = m := by
    change (m.map u).map Subtype.val = m
    rw [Measure.map_map measurable_subtype_coe hu]
    change m.map (fun ω => (u ω).1) = m
    rw [Measure.map_congr hue, Measure.map_id]
  have hBrown (i : Fin k) : PathLaws.is_two_sided_brownian_with_drift
      (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) := by
    have he : Measurable (fun Y : Fin k → PinnedPath => (Y i).1) :=
      measurable_subtype_coe.comp (measurable_pi_apply i)
    have h := brownian_map_iff (ν : Measure (HeightSlopeState lam.1))
      Subtype.val measurable_subtype_coe (fun Y : Fin k → PinnedPath => (Y i).1) he 1 (lam.1 i)
    rw [hν] at h
    exact h.mp (hBm i)
  have hνmu : is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν) :=
    hν.symm ▸ hm
  -- The finite horizon prescription also identifies the whole initial density tuple.
  let den (a : HeightSlopeState lam.1) :=
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (a.1 i).1)
  have hden : Measurable den := height_density_measurable lam.1 β
  have hνden : (ν : Measure (HeightSlopeState lam.1)).map den =
      (θ : Measure HorizonPath).map (horizonExpProjection β lam.1) := by
    let J := PathLaws.Cadlag.profileProjection lam.1
    have hJ : Measurable J := PathLaws.Cadlag.measurable_profileProjection_provider _
    let expScale (f : C(ℝ, Fin k → ℝ)) : C(ℝ, Fin k → ℝ) :=
      ⟨fun x i => Real.exp (β.1 * f x i), continuous_pi fun i => by fun_prop⟩
    have hExp : Measurable expScale := ContinuousMap.measurable_iff_eval.mpr fun x =>
      Measurable.of_eval fun i => Real.measurable_exp.comp (measurable_const.mul
        ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval x)))
    let pack (f : Fin k → PinnedPath) :=
      PathLaws.WholeLine.bundleProfiles (fun i => (f i).1)
    have hpack : Measurable pack :=
      PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
        measurable_forget_pinning
    change (θ : Measure HorizonPath).map J = m.map pack at hproj
    change _ = (θ : Measure HorizonPath).map (expScale ∘ J)
    rw [← Measure.map_map hExp hJ, hproj, ← hν, Measure.map_map hpack measurable_subtype_coe,
      Measure.map_map hExp (hpack.comp measurable_subtype_coe)]
    rfl
  -- Use Theorem 4.2 on the independent horizon and common noise.
  have hstat := height_stationary_of_horizon_density P W hW Z hZ β lam S hSm hS
    ν θ hθ hνden
  -- Identify the whole forward evolution with the restriction of the two-sided law.
  obtain ⟨ι, _, _, P₀, W₀, Z₀, B, hW₀, hrecall, hZ₀, hB⟩ :=
    exists_canonical_horizon_busemann
  obtain ⟨Q, hQprob, hQinv, hQerg, _, hQfwd⟩ :=
    h_exists_kpz_height_forward_path_law P W hW Z hZ ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B hB
      β k lam S hSm hS ν hνmu
  -- An event invariant under every shift is invariant under the ergodic unit shift.
  let : IsProbabilityMeasure Q := hQprob
  have herg : is_kpz_height_ergodic P lam.1 S ν := by
    refine ⟨Measurable.of_eval hSm, Q, hQprob, hQinv,
      ⟨Measurable.of_eval fun t => measurable_pi_apply (t : ℝ), hQfwd⟩, ?_⟩
    intro A hAm hA
    have hinv : (tupleTimeShift 1) ⁻¹' A =ᵐ[Q] A :=
      (hA 1).mono fun _ h => propext h
    rcases (hQerg 1 one_ne_zero).quasiErgodic.ae_empty_or_univ₀ hAm.nullMeasurableSet hinv with
      h | h
    · exact Or.inl (ae_eq_empty.mp h)
    · exact Or.inr (by simpa only [measure_univ] using measure_congr h)
  refine ⟨S, hSm, hS, ν, hstat, herg, ?_, hνmu, ?_, hBrown⟩
  · intro ν' hν'st _hν'erg
    -- Transfer the competing law to positive densities on the independent product.
    let R := P.prod (ν' : Measure (HeightSlopeState lam.1))
    let g (p : Ω × HeightSlopeState lam.1) (i : Fin k) (x : ℝ) :
        AppendixC.PositiveReal := ⟨Real.exp (β.1 * p.2.1 i x), Real.exp_pos _⟩
    let W' := fun h (p : Ω × HeightSlopeState lam.1) => W h p.1
    let Z' := fun p : Ω × HeightSlopeState lam.1 => Z p.1
    have hW' : GreensCDRP.IsWhiteNoise R W' :=
      GreensCDRP.isWhiteNoise_comp_measurePreserving measurePreserving_fst hW
    have hZ' : GreensCDRP.IsNormalizedGreenField R W' Z' :=
      GreensCDRP.isNormalizedGreenField_prod_fst _ hZ
    have hg : ∀ i : Fin k, Measurable (fun p : (Ω × HeightSlopeState lam.1) × ℝ => g p.1 i p.2) := by
      intro i
      have hC : Measurable (fun F : HeightSlopeState lam.1 => (F.1 i).1) :=
        measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
      exact (Real.measurable_exp.comp (measurable_const.mul
        (continuous_eval.measurable.comp ((hC.comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd)))).subtype_mk
    have hgclass : ∀ᵐ p ∂ R, ∀ i : Fin k, g p i ∈ sheStaticInitialDataClass (β.1 * lam.1 i) :=
      Eventually.of_forall fun p i => h_exp_height_static_class β _ _ (p.2.2 i)
    have hgpin : ∀ᵐ p ∂ R, ∀ i : Fin k, (g p i 0 : ℝ) = 1 := by
      exact Eventually.of_forall fun p i => by
        change Real.exp (β.1 * p.2.1 i 0) = 1
        rw [(p.2.1 i).2, mul_zero, Real.exp_zero]
    let enc (u : C(ℝ, Fin k → ℝ)) (x : ℝ) (i : Fin k) := u x i
    have henc : @Measurable _ _ inferInstance (sheTupleFunctionSigma k) enc :=
      measurable_iff_le_map.mpr le_rfl
    let : MeasurableSpace (ℝ → Fin k → ℝ) := sheTupleFunctionSigma k
    have hgind : Indep
        (MeasurableSpace.comap (fun p x i => (g p i x : ℝ)) (sheTupleFunctionSigma k))
        (GreensCDRP.noiseSigma R W' 0 ⊤ (EReal.coe_lt_top 0)) R := by
      -- Product independence persists after adjoining the probability-null sigma-algebra.
      let Wfull (p : Ω × HeightSlopeState lam.1) h := W' h p
      have hi : IndepFun (enc ∘ den ∘ Prod.snd) Wfull R :=
        (indepFun_prod (X := fun ω h => W h ω) (Y := enc ∘ den)
          (Measurable.of_eval hW.1) (henc.comp hden)).symm
      refine indep_of_indep_of_le_right (GreensCDRP.indep_sup_nullSigmaAlgebra_right R hi) ?_
      unfold GreensCDRP.noiseSigma
      apply sup_le_sup _ le_rfl
      apply iSup₂_le
      intro f _
      exact ((measurable_pi_apply f).comp (comap_measurable Wfull)).comap_le
    have hinmap : R.map (den ∘ Prod.snd) = (ν' : Measure (HeightSlopeState lam.1)).map den := by
      have hSnd : MeasurePreserving Prod.snd R (ν' : Measure (HeightSlopeState lam.1)) :=
        measurePreserving_snd
      rw [← Measure.map_map hden hSnd.measurable, hSnd.map_eq]
    obtain ⟨U, _, hU⟩ := exists_normalized_she_tuple_of_mem_static_initial_data_class
      R W' hW' Z' hZ' β k (fun i => β.1 * lam.1 i) g hg hgclass
    have hgstat : she_tuple_invariant_law R Z' β g := by
      -- At fixed positive time any density solution has the same finite evaluations
      -- as the exponentiated pinned height. Extend rational equality by continuity.
      intro t ht
      let V := U ⟨t, ht⟩
      have hV : ∀ᵐ p ∂ R, is_she_tuple_evolution (Z' p) β (g p) t (V p) :=
        hU.mono fun p hp y i => hp ⟨t, ht⟩ y i
      refine ⟨V, hV, ?_⟩
      let st : ℝ≥0 := ⟨t, ht.le⟩
      let L (p : Ω × HeightSlopeState lam.1) := den (S p.1 st p.2)
      have hLm : Measurable L := hden.comp (hSm st)
      have hrat (x : ℚ) := height_forward_finite_readout P Z hZ.1 β lam.1 S hSm hS ν' 1 1
        (fun _ => st) (fun _ => ht) (fun _ => (x : ℝ))
      have hratAll := ae_all_iff.mpr hrat
      have hVL : V =ᵐ[R] L := by
        filter_upwards [hV, hratAll] with p hp hq
        apply ContinuousMap.ext
        exact congrFun (Rat.denseRange_cast.equalizer (V p).continuous (L p).continuous (by
          funext (x : ℚ) i
          change V p x i = L p x i
          have hvx := congrFun (congrFun (hq x (0 : Fin 1)) i) (0 : Fin 1)
          obtain ⟨_, _, _, _, _, _, hratio⟩ := hp x i
          refine hratio.trans ?_
          rw [show (L p) x i = Real.exp (β.1 * (S p.1 st p.2).1 i x) from rfl, hvx]
          unfold normalizedSheFiniteEvaluation
          apply congrArg₂ (· / ·)
          all_goals
            exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)))
      have hVenc : enc ∘ V =ᵐ[R] enc ∘ L := hVL.mono fun p hp => congrArg enc hp
      have hLmap : R.map L = (ν' : Measure (HeightSlopeState lam.1)).map den :=
        (Measure.map_map hden (hSm st)).symm.trans (congrArg (Measure.map den) (hν'st st).2)
      change IdentDistrib (enc ∘ V) (enc ∘ den ∘ Prod.snd) R R
      refine ⟨(henc.comp hLm).aemeasurable.congr hVenc.symm,
        (henc.comp (hden.comp measurable_snd)).aemeasurable, ?_⟩
      rw [Measure.map_congr hVenc, ← Measure.map_map henc hLm, hLmap,
        ← Measure.map_map henc (hden.comp measurable_snd), hinmap]
    obtain ⟨G, _, hGeq, hid⟩ :=
      h_she_invariant_law_unique_provider R W' hW' Z' hZ' β k _hk (fun i => β.1 * lam.1 i)
        g hg hgclass hgpin hgind hgstat ι P₀ W₀ hW₀ hrecall Z₀ hZ₀
    have hId := hid B hB
    -- Theorem 3.3 identifies the exponentiated competing law with the Busemann density law.
    have hGden : G =ᵐ[R] den ∘ Prod.snd := by
      filter_upwards [hGeq] with p hp
      ext x i
      exact hp x i
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P₀.1
    let Pc := HermiteSobolev.completedMeasure P₀.1
    let : IsProbabilityMeasure Pc := ⟨P₀.2.1.measure_univ⟩
    let b (ω : HermiteSobolev.HDual) := sheBusemannDensityTuple β (fun i => β.1 * lam.1 i) (B ω)
    have hν'den : (ν' : Measure (HeightSlopeState lam.1)).map den = Pc.map b := by
      have hidmap := hId.map_eq
      change R.map G = Pc.map b at hidmap
      rw [← hinmap, ← Measure.map_congr hGden, hidmap]
    -- Compose Corollary 4.3 with the exponentiated projection at the given drifts.
    obtain ⟨V, _, hV, hVlaw⟩ :=
      identDistrib_busemann_horizon_readout ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B hB β θ hθ
    have hBexp : b =ᵐ[Pc] horizonExpProjection β lam.1 ∘ V := by
      filter_upwards [hV] with ω hω
      ext x i
      change Real.exp (B ω (β.1 * lam.1 i / β.1 ^ 2) .plus
        ((β.1 ^ 4 * 0, β.1 ^ 2 * 0), (β.1 ^ 4 * 0, β.1 ^ 2 * x))) =
        Real.exp (β.1 * (V ω).1 (lam.1 i) x)
      rw [(hω (lam.1 i) x).1, mul_zero, mul_zero, mul_div_cancel₀ _ β.2.ne',
        show β.1 * lam.1 i / β.1 ^ 2 = lam.1 i / β.1 by field_simp]
    have hBmap : Pc.map b = (θ : Measure HorizonPath).map (horizonExpProjection β lam.1) :=
      (Measure.map_congr hBexp).trans
        ((hVlaw.comp (measurable_horizonExpProjection β lam.1)).map_eq)
    -- Taking the pinned logarithm recovers the slope-state law.
    exact Subtype.ext (map_height_density_injective lam.1 β
      (hν'den.trans (hBmap.trans hνden.symm)))
  · intro νY hνY
    -- Lift the simplex realization for the supplied Brownian input law to the same slope state.
    obtain ⟨F, hF, hFformula, hFmap⟩ :=
      h_exists_busedrift_simplex_realization β lam _ hνmu νY hνY
    rw [hν] at hFmap
    have hSlopeF : ∀ᵐ Y ∂νY, ∀ i, height_drift_condition (F Y i).1 (lam.1 i) := by
      rw [← hFmap] at hSlope
      exact ae_of_ae_map hF.aemeasurable hSlope
    obtain ⟨U, hU, hUF⟩ := lift_height_slope_ae νY lam.1 F hF hSlopeF
    refine ⟨U, hU, ?_, ?_⟩
    · filter_upwards [hUF, hFformula] with Y hY hD
      exact hY.symm ▸ hD
    · have hmU : (νY.map U).map Subtype.val = m := by
        rw [Measure.map_map measurable_subtype_coe hU]
        change νY.map (fun ω => (U ω).1) = m
        rw [Measure.map_congr hUF, hFmap]
      apply Measure.ext
      intro A hA
      obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
      rw [← Measure.map_apply measurable_subtype_coe hE, hmU, ← hν,
        Measure.map_apply measurable_subtype_coe hE]

/-- H Theorem 1.1, `thm:Busedrift`, with KH-E1 and KH-E2. The Brownian simplex
law is the unique jointly stationary and ergodic height law in the prescribed
slope class. The assembly in `busedrift_invariant_height_law_provider_of_deps`
uses `exists_kpz_height_slope_evolution`, `exists_kpz_height_forward_path_law`,
`exp_height_static_class`, `she_invariant_law_unique_provider`, and
`exists_busedrift_simplex_realization`. -/
theorem busedrift_invariant_height_law_provider {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (β : PositiveTemperature) (k : ℕ) (_hk : 0 < k)
    (lam : OrderedDrifts k) :
    ∃ S : KpzHeightEvolution Ω lam.1,
      (∀ t : ℝ≥0, Measurable
        (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2)) ∧
      (∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        is_kpz_height_evolution (Z ω) β F.1 t (S ω t F).1) ∧
      ∃ ν : ProbabilityMeasure (HeightSlopeState lam.1),
        is_kpz_height_stationary P lam.1 S ν ∧
        is_kpz_height_ergodic P lam.1 S ν ∧
        (∀ ν' : ProbabilityMeasure (HeightSlopeState lam.1),
          is_kpz_height_stationary P lam.1 S ν' →
          is_kpz_height_ergodic P lam.1 S ν' → ν' = ν) ∧
        is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν) ∧
        (∀ νY : Measure (Fin k → PinnedPath), is_nu lam νY →
          ∃ F : (Fin k → PinnedPath) → HeightSlopeState lam.1, Measurable F ∧
            (∀ᵐ Y ∂νY, is_busedrift_tuple β Y (F Y).1) ∧
            Measure.map F νY = (ν : Measure (HeightSlopeState lam.1))) ∧
        ∀ i : Fin k, PathLaws.is_two_sided_brownian_with_drift
          (fun F : HeightSlopeState lam.1 => (F.1 i).1) ν 1 (lam.1 i) := by
  -- Supply the evolution, its path law, the slope and density comparison, and the realization.
  exact busedrift_invariant_height_law_provider_of_deps
    exists_kpz_height_slope_evolution exists_kpz_height_forward_path_law exp_height_static_class
    she_invariant_law_unique_provider exists_busedrift_simplex_realization
    P W hW Z hZ β k _hk lam

end KPZHorizon

end
