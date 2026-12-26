module

public import KPZHorizon.Provider.SHE.Busemann.ExistsSheBusemannProcessAux
public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannGreenSigma
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannSpatialProfile
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannRecoveryIntegrand
public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticBusemannLimit
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZErgodicity.Frozen.Main.Busemann.OriginalPastNoise
public import KPZErgodicity.Frozen.Main.Busemann.OriginalFutureNoise
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastSigma
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleReflection
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalSlopeEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEmptyEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalCountableDenseEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEdgeSlopes
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZHorizon.SHE.Final.BusemannGreenScaling
public import KPZHorizon.SHE.Final.BusemannPastNoise
public import KPZHorizon.SHE.Final.BusemannPropertyScaling
public import KPZHorizon.SHE.Final.BusemannGreenFullEvent
public import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

namespace KPZHorizon

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology

private abbrev SheGreenPath := C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)

private theorem measurable_signed_coordinate (lam : ℝ) (sig : BusemannSign) :
    @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam sig) :=
  Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))

private theorem measurable_signed_map (T : SignedCocycle → SignedCocycle)
    (h : ∀ lam sig, @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b => T b lam sig)) :
    @Measurable _ _ signedCocycleSigma signedCocycleSigma T := by
  apply Measurable.of_comap_le
  simp only [signedCocycleSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_le fun lam => iSup_le fun sig => (h lam sig).comap_le

private theorem measurable_she_busemann_profile (t lam : ℝ) :
    @Measurable _ _ signedCocycleSigma inferInstance
      (fun b => sheBusemannSpatialProfile b t lam) :=
  ((ContinuousMap.continuous_precomp
    (⟨fun x : ℝ => ((t, 0), (t, x)), by fun_prop⟩ :
      C(ℝ, (ℝ × ℝ) × (ℝ × ℝ)))).measurable).comp
    (measurable_signed_coordinate lam .plus)

private theorem measurable_signed_shift (r z : ℝ) :
    @Measurable _ _ signedCocycleSigma signedCocycleSigma (signedCocycleShift r z) := by
  apply measurable_signed_map
  intro lam sig
  let Q : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((q.1.1 + r, q.1.2 + z), (q.2.1 + r, q.2.2 + z)), by fun_prop⟩
  exact (ContinuousMap.continuous_precomp Q).measurable.comp
    (measurable_signed_coordinate lam sig)

private theorem measurable_signed_reflection :
    @Measurable _ _ signedCocycleSigma signedCocycleSigma signedCocycleReflection := by
  apply measurable_signed_map
  intro lam sig
  let Q : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((q.1.1, -q.1.2), (q.2.1, -q.2.2)), by fun_prop⟩
  exact (ContinuousMap.continuous_precomp Q).measurable.comp
    (measurable_signed_coordinate (-lam) (busemannSignSwap sig))

private theorem full_event_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {p : Measure Ω} [IsProbabilityMeasure p] [p.IsComplete] {good : Ω → Prop}
    (h : ∀ᵐ ω ∂p, good ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ p E = 1 ∧ ∀ ω ∈ E, good ω := by
  let E := {ω | good ω}
  have hnull : p Eᶜ = 0 := ae_iff.mp h
  have hE : MeasurableSet E := (measurableSet_of_null hnull).of_compl
  exact ⟨E, hE, (mem_ae_iff_prob_eq_one hE).mp h, fun _ hω => hω⟩

private theorem ae_green_property_of_borel_full_event
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    {G G₀ : HermiteSobolev.HDual → SheGreenPath}
    (hG₀ : Measurable G₀)
    (hLaw : @IdentDistrib _ _ SheGreenPath
      (HermiteSobolev.completedSigma P) (HermiteSobolev.completedSigma P)
      inferInstance G G₀ (HermiteSobolev.completedMeasure P) (HermiteSobolev.completedMeasure P))
    {good : SheGreenPath → Prop}
    (hE : ∃ E : Set SheGreenPath, MeasurableSet E ∧ P.map G₀ E = 1 ∧ ∀ g ∈ E, good g) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, good (G ω) := by
  obtain ⟨E, hEm, hEone, hgood⟩ := hE
  have hpre := hG₀ hEm
  have hmass : P (G₀ ⁻¹' E) = 1 := (Measure.map_apply hG₀ hEm).symm.trans hEone
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let p := HermiteSobolev.completedMeasure P
  let : IsProbabilityMeasure p := ⟨measure_univ (μ := P)⟩
  have hpre' : MeasurableSet (G₀ ⁻¹' E) := hpre.nullMeasurableSet
  have h₀ : ∀ᵐ ω ∂p, G₀ ω ∈ E :=
    (mem_ae_iff_prob_eq_one hpre').mpr ((Measure.completion_apply P _).trans hmass)
  exact (hLaw.symm.ae_mem_snd hEm h₀).mono (fun _ hω => hgood _ hω)

set_option linter.unusedVariables false in
/-- Assemble the signed process and its laws in H `thm:SHEbuse`, `Zbeq` and KH-E31–33.
This uses `she_busemann_green_reconstruction` (KH-PROVE-FINAL-BUSE-GREEN),
`she_busemann_past_noise_of_ratio_limits` (KH-PROVE-FINAL-BUSE-PAST),
`she_scaled_busemann_events` and `she_scaled_busemann_laws` (KH-PROVE-FINAL-BUSE-TRANSPORT),
and `exists_borel_she_green_full_event` (KH-PROVE-FINAL-BUSE-EVENT). -/
theorem exists_she_busemann_process_provider_of_deps
    (h_she_busemann_green_reconstruction : ∀
        (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (β : PositiveTemperature),
        ∃ F : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
          @Measurable _ _ inferInstance signedCocycleSigma F ∧
          @Measurable _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma
            (fun ω => F (GreensCDRP.sheGreen (Z ω) β.1)) ∧
          ∀ B : HermiteSobolev.HDual → SignedCocycle,
            is_original_noise_busemann P.1 W Z B →
            (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
              F (sheUnitTemperatureGreen (Z ω) β.1 β.2) = sheScaledBusemann β (B ω)) ∧
            @IdentDistrib _ _ (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
              (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
              sheBusemannGreenSigma
              (fun ω => (F (GreensCDRP.sheGreen (Z ω) β.1), GreensCDRP.sheGreen (Z ω) β.1))
              (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
              (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1))
    (h_she_busemann_past_noise_of_ratio_limits : ∀
        (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (β : PositiveTemperature) (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B)
        (hratio : ∀ (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)),
          ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
            ∃ v : ℕ → ℝ,
              (∀ᶠ n : ℕ in atTop,
                let r := -((n : ℝ) + 1)
                let z := (lam : ℝ) * ((n : ℝ) + 1)
                ∃ (hrs : r < (q.1.1 : ℝ)) (hrt : r < (q.2.1 : ℝ)),
                  let G := GreensCDRP.sheGreen (Z ω) β.1
                  0 < G ⟨(r, z, q.1.1, q.1.2), hrs⟩ ∧
                  v n = G ⟨(r, z, q.2.1, q.2.2), hrt⟩ / G ⟨(r, z, q.1.1, q.1.2), hrs⟩) ∧
              Tendsto v atTop (𝓝 (Real.exp (B ω lam .minus (rationalCocycleEndpoint q)))))
        (hsigned : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
          ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
            dense_signed_limit rationalBusemannSlopes
              (fun mu => B ω mu.1 .minus) lam sig q (B ω lam sig q)),
        ∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P W T ∧
          Indep (busemannPastSigma B T) (originalFutureNoise P W T)
            (HermiteSobolev.completedMeasure P))
    (h_she_scaled_busemann_events : ∀
        (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B)
        (β : PositiveTemperature),
        let b := fun ω => sheScaledBusemann β (B ω)
        let G := fun ω => sheUnitTemperatureGreen (Z ω) β.1 β.2
        (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
          b ω lam .minus = b ω lam .plus ∧ is_she_point_busemann_limit (G ω) (b ω lam .plus) lam) ∧
        ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        (∀ lam : ℝ, lam ∉ exceptionalSlopes (b ω) →
          is_she_point_busemann_limit (G ω)
            (b ω lam .plus) lam) ∧
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => b ω lam sig q)) ∧
        ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
          b ω alpha .minus ((t,x),(t,y)) ≤ b ω alpha .plus ((t,x),(t,y)) ∧
          b ω alpha .plus ((t,x),(t,y)) < b ω lam .minus ((t,x),(t,y)) ∧
          b ω lam .minus ((t,x),(t,y)) ≤ b ω lam .plus ((t,x),(t,y))) ∧
         (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (b ω) →
          b ω lam .minus ((t,x),(t,y)) < b ω lam .plus ((t,x),(t,y))) ∧
         ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (b ω) = exceptionalEdgeSlopes (b ω) a) ∧
        (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
          b ω lam sig ((r,x),(s,y)) + b ω lam sig ((s,y),(t,z)) =
            b ω lam sig ((r,x),(t,z))) ∧
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun alpha : ℝ => b ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (b ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun alpha : ℝ => b ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (b ω lam .plus ((s,x),(t,y))))) ∧
        (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          let g := sheBusemannRecoveryIntegrand (G ω)
            (b ω lam sig) s x r t y hrt
          Integrable g ∧ Real.exp (b ω lam sig ((s,x),(t,y))) = ∫ z, g z) ∧
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (b ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            is_she_static_busemann_limit (G ω)
              (b ω lam .plus) f)
    (h_she_scaled_busemann_laws : ∀
        (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B)
        (β : PositiveTemperature),
        let b := fun ω => sheScaledBusemann β (B ω)
        let p := HermiteSobolev.completedMeasure P.1
        (∀ t lam : ℝ,
          @PathLaws.is_two_sided_brownian_with_drift _ (HermiteSobolev.completedSigma P.1)
            (fun ω => sheBusemannSpatialProfile (b ω) t lam) p (β.1 ^ 2) lam) ∧
        (∀ r z : ℝ,
          @IdentDistrib _ _ SignedCocycle
            (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
            signedCocycleSigma b (fun ω => signedCocycleShift r z (b ω)) p p) ∧
        (@IdentDistrib _ _ SignedCocycle
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          signedCocycleSigma b (fun ω => signedCocycleReflection (b ω)) p p) ∧
        ((∀ᵐ ω ∂p, exceptionalSlopes (b ω) = ∅) ∨
          ∀ᵐ ω ∂p, (exceptionalSlopes (b ω)).Countable ∧ Dense (exceptionalSlopes (b ω))))
    (h_exists_borel_she_green_full_event : ∀
        (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
        (G : HermiteSobolev.HDual → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
        (hG : Measurable G)
        (good : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → Prop)
        (hgood : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, good (G ω)),
        ∃ E : Set C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
          MeasurableSet E ∧ P.map G E = 1 ∧ ∀ g ∈ E, good g)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature) :
    ∃ Bβ : HermiteSobolev.HDual → SignedCocycle,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma Bβ ∧
      -- Green reconstruction and time-cut measurability, KH-E32.
      (∃ F : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
        @Measurable _ _ inferInstance signedCocycleSigma F ∧
        ∀ ω, Bβ ω = F (GreensCDRP.sheGreen (Z ω) β.1)) ∧
      (∀ T : ℝ, busemannPastSigma Bβ T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma Bβ T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      -- eqn:buselim and fixed_not: one event for each deterministic direction.
      (∀ lam : ℝ, ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          Bβ ω lam .minus = Bβ ω lam .plus ∧
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
      -- Zbeq: one joint field law, for every characterized unit-temperature representative.
      (∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W Z B →
        @IdentDistrib _ _ (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          sheBusemannGreenSigma
          (fun ω => (Bβ ω, GreensCDRP.sheGreen (Z ω) β.1))
          (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (i), itm:BuseBM. The library parameter is the variance rate.
      (∀ t lam : ℝ,
        @PathLaws.is_two_sided_brownian_with_drift _ (HermiteSobolev.completedSigma P.1)
          (fun ω => sheBusemannSpatialProfile (Bβ ω) t lam)
          (HermiteSobolev.completedMeasure P.1) (β.1 ^ 2) lam) ∧
      -- (ii), itm:SHEbuseshift: equality in law of the entire signed family.
      (∀ r z : ℝ,
        @IdentDistrib _ _ SignedCocycle
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          signedCocycleSigma Bβ (fun ω => signedCocycleShift r z (Bβ ω))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iii), itm:SHEBusereflect: reflection exchanges the one-sided signs.
      (@IdentDistrib _ _ SignedCocycle
        (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
        signedCocycleSigma Bβ (fun ω => signedCocycleReflection (Bβ ω))
        (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iv), itm:SHEBuseP0: fix the direction before taking probability.
      (∀ lam : ℝ,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
          (exceptionalSlopeEvent Bβ lam) ∧
        HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent Bβ lam) = 0) ∧
      -- (v), itm:SHEBusedichot: almost-sure dichotomy for exceptional slopes.
      ((∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalEmptyEvent Bβ) ∨
        (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent Bβ)) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        -- eqn:buselim, KH-E3: the common event covers every nonexceptional direction.
        (∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
        -- (vi), itm:SHEBusecont.
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Bβ ω lam sig q)) ∧
        -- (vii), itm:SHEBusemont, including strict separation and every nonzero edge.
        ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
          Bβ ω alpha .minus ((t,x),(t,y)) ≤ Bβ ω alpha .plus ((t,x),(t,y)) ∧
          Bβ ω alpha .plus ((t,x),(t,y)) < Bβ ω lam .minus ((t,x),(t,y)) ∧
          Bβ ω lam .minus ((t,x),(t,y)) ≤ Bβ ω lam .plus ((t,x),(t,y))) ∧
         (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (Bβ ω) →
          Bβ ω lam .minus ((t,x),(t,y)) < Bβ ω lam .plus ((t,x),(t,y))) ∧
         ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (Bβ ω) = exceptionalEdgeSlopes (Bβ ω) a) ∧
        -- (viii), itm:SHEbuseadd: there is no endpoint time ordering.
        (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
          Bβ ω lam sig ((r,x),(s,y)) + Bβ ω lam sig ((s,y),(t,z)) =
            Bβ ω lam sig ((r,x),(t,z))) ∧
        -- (ix), itm:SHEBusemontlim: either sign has the same one-sided limits.
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (Bβ ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (Bβ ω lam .plus ((s,x),(t,y))))) ∧
        -- (x), itm:SHEBuseevolve: the first endpoint is unrestricted.
        (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          let g := sheBusemannRecoveryIntegrand (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam sig) s x r t y hrt
          Integrable g ∧ Real.exp (Bβ ω lam sig ((s,x),(t,y))) = ∫ z, g z) ∧
        -- (xi), itm:conv. KH-E33: static ratio limit for the full prescribed class.
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            is_she_static_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
              (Bβ ω lam .plus) f := by
  -- Reconstruct on the supplied Green field and choose the characterized unit witness.
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  obtain ⟨F, hF, hBβ, hJoint⟩ := h_she_busemann_green_reconstruction ι P W hW hrecall Z hZ β
  let G : HermiteSobolev.HDual → SheGreenPath := fun ω => GreensCDRP.sheGreen (Z ω) β.1
  let G₀ : HermiteSobolev.HDual → SheGreenPath :=
    fun ω => sheUnitTemperatureGreen (Z ω) β.1 β.2
  let Bβ : HermiteSobolev.HDual → SignedCocycle := fun ω => F (G ω)
  let b : HermiteSobolev.HDual → SignedCocycle := fun ω => sheScaledBusemann β (B ω)
  have hG₀ : Measurable G₀ := (measurable_she_unit_temperature_green β.1 β.2).comp hZ.1
  obtain ⟨hMatch, hPair⟩ := hJoint B hB
  obtain ⟨hFixed₀, hCommon₀⟩ := h_she_scaled_busemann_events ι P W hW hrecall Z hZ B hB β
  obtain ⟨hBrownian₀, hShift₀, hReflection₀, hDichotomy₀⟩ :=
    h_she_scaled_busemann_laws ι P W hW hrecall Z hZ B hB β
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let : MeasurableSpace (SignedCocycle × SheGreenPath) := sheBusemannGreenSigma
  let p := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure p := ⟨measure_univ (μ := P.1)⟩
  let : p.IsComplete := by change P.1.completion.IsComplete; infer_instance

  -- Project the joint law and pull Borel conull Green events back to the actual field.
  have hGreenLaw : IdentDistrib G G₀ p p := hPair.comp measurable_snd
  have hSignedLaw : IdentDistrib Bβ b p p := hPair.comp measurable_fst
  have hTransfer (good : SheGreenPath → Prop) (hgood : ∀ᵐ ω ∂p, good (G₀ ω)) :
      ∀ᵐ ω ∂p, good (G ω) :=
    ae_green_property_of_borel_full_event P.1 hG₀ hGreenLaw
      (h_exists_borel_she_green_full_event P.1 G₀ hG₀ good hgood)
  have hFixed (lam : ℝ) : ∀ᵐ ω ∂p,
      Bβ ω lam .minus = Bβ ω lam .plus ∧
        is_she_point_busemann_limit (G ω) (Bβ ω lam .plus) lam := by
    apply hTransfer (fun g => F g lam .minus = F g lam .plus ∧
      is_she_point_busemann_limit g (F g lam .plus) lam)
    filter_upwards [hMatch, hFixed₀ lam] with ω hω hfixed
    change F (G₀ ω) = b ω at hω
    rw [hω]
    exact hfixed
  -- Transfer the simultaneous point, cocycle, slope, recovery and static clauses together.
  let common (g : SheGreenPath) (c : SignedCocycle) : Prop :=
    (∀ lam : ℝ, lam ∉ exceptionalSlopes c →
      is_she_point_busemann_limit g
        (c lam .plus) lam) ∧
    (∀ (lam : ℝ) (sig : BusemannSign),
      Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => c lam sig q)) ∧
    ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
      c alpha .minus ((t,x),(t,y)) ≤ c alpha .plus ((t,x),(t,y)) ∧
      c alpha .plus ((t,x),(t,y)) < c lam .minus ((t,x),(t,y)) ∧
      c lam .minus ((t,x),(t,y)) ≤ c lam .plus ((t,x),(t,y))) ∧
     (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes c →
      c lam .minus ((t,x),(t,y)) < c lam .plus ((t,x),(t,y))) ∧
     ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes c = exceptionalEdgeSlopes c a) ∧
    (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
      c lam sig ((r,x),(s,y)) + c lam sig ((s,y),(t,z)) =
        c lam sig ((r,x),(t,z))) ∧
    (∀ (s x t y lam : ℝ) (sig : BusemannSign),
      Tendsto (fun alpha : ℝ => c alpha sig ((s,x),(t,y))) (𝓝[<] lam)
        (𝓝 (c lam .minus ((s,x),(t,y)))) ∧
      Tendsto (fun alpha : ℝ => c alpha sig ((s,x),(t,y))) (𝓝[>] lam)
        (𝓝 (c lam .plus ((s,x),(t,y))))) ∧
    (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
      let integrand := sheBusemannRecoveryIntegrand g
        (c lam sig) s x r t y hrt
      Integrable integrand ∧ Real.exp (c lam sig ((s,x),(t,y))) = ∫ z, integrand z) ∧
    ∀ lam : ℝ, lam ∉ exceptionalSlopes c →
      ∀ f ∈ sheStaticInitialDataClass lam,
        is_she_static_busemann_limit g
          (c lam .plus) f

  have hCommon : ∀ᵐ ω ∂p, common (G ω) (Bβ ω) := by
    apply hTransfer (fun g => common g (F g))
    filter_upwards [hMatch, hCommon₀] with ω hω hcommon
    change F (G₀ ω) = b ω at hω
    rw [hω]
    exact hcommon

  -- On the actual Green field, exponentiate each rational ray limit and
  -- restrict the one-sided real limits to obtain the strict-past inputs.
  have hPast := h_she_busemann_past_noise_of_ratio_limits P.1 W hW Z hZ β Bβ hBβ
    (by
      intro lam q
      filter_upwards [hFixed (lam : ℝ)] with ω hω
      obtain ⟨v, hv, hlim⟩ :=
        she_point_ratio_limit_on_rational_ray (G ω) (Bβ ω lam .plus) lam q hω.2
      refine ⟨v, hv, ?_⟩
      rw [hω.1]
      exact hlim)
    (by
      filter_upwards [hCommon] with ω hω
      obtain ⟨_, _, _, _, hSides, _, _⟩ := hω
      exact dense_signed_limit_of_one_sided_limits (Bβ ω)
        (fun s x t y lam => hSides s x t y lam .minus))

  -- Apply the profile, shift and reflection maps to the entire signed-field law.
  have hBrownian t lam := PathLaws.brownian_drift_of_identDistrib (hBrownian₀ t lam)
    (hSignedLaw.symm.comp (measurable_she_busemann_profile t lam))
  have hShift (r z : ℝ) :
      IdentDistrib Bβ (fun ω => signedCocycleShift r z (Bβ ω)) p p :=
    hSignedLaw.trans ((hShift₀ r z).trans (hSignedLaw.symm.comp (measurable_signed_shift r z)))
  have hReflection : IdentDistrib Bβ (fun ω => signedCocycleReflection (Bβ ω)) p p :=
    hSignedLaw.trans (hReflection₀.trans (hSignedLaw.symm.comp measurable_signed_reflection))

  -- Equal signs at a fixed direction give a measurable null exceptional event.
  have hExceptional (lam : ℝ) :
      MeasurableSet (exceptionalSlopeEvent Bβ lam) ∧ p (exceptionalSlopeEvent Bβ lam) = 0 := by
    have hn : p (exceptionalSlopeEvent Bβ lam) = 0 := by
      have hae : ∀ᵐ ω ∂p, ω ∉ exceptionalSlopeEvent Bβ lam := by
        exact (hFixed lam).mono fun ω hω => by
          rintro ⟨s, x, t, y, hne⟩
          exact hne (congrArg (fun c : ContinuousCocycle => c ((s, x), (t, y))) hω.1)
      simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp hae)
    exact ⟨measurableSet_of_null hn, hn⟩
  -- Transfer the almost-sure property in whichever branch holds for the reference field.
  have hTransferCocycle {good : SignedCocycle → Prop} (hgood : ∀ᵐ ω ∂p, good (b ω)) :
      ∀ᵐ ω ∂p, good (Bβ ω) := by
    apply hTransfer (fun g => good (F g))
    filter_upwards [hMatch, hgood] with ω hω hg
    change F (G₀ ω) = b ω at hω
    rw [hω]
    exact hg
  have hDichotomy : (∀ᵐ ω ∂p, ω ∈ exceptionalEmptyEvent Bβ) ∨
      (∀ᵐ ω ∂p, ω ∈ exceptionalCountableDenseEvent Bβ) :=
    hDichotomy₀.imp
      (hTransferCocycle (good := fun c => exceptionalSlopes c = ∅))
      (hTransferCocycle (good := fun c =>
        (exceptionalSlopes c).Countable ∧ Dense (exceptionalSlopes c)))

  -- Keep each fixed-direction event separate from the one common event.
  exact ⟨Bβ, hBβ, ⟨F, hF, fun _ => rfl⟩, hPast,
    fun lam => full_event_of_ae (hFixed lam), fun B' hB' => (hJoint B' hB').2, hBrownian, hShift,
    hReflection, hExceptional, hDichotomy, full_event_of_ae hCommon⟩

/-- The general-temperature signed SHE Busemann process exists with its laws and limits,
as in H `thm:SHEbuse`, `Zbeq` and KH-E31–33. -/
theorem exists_she_busemann_process_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature) :
    ∃ Bβ : HermiteSobolev.HDual → SignedCocycle,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma Bβ ∧
      -- Green reconstruction and time-cut measurability, KH-E32.
      (∃ F : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
        @Measurable _ _ inferInstance signedCocycleSigma F ∧
        ∀ ω, Bβ ω = F (GreensCDRP.sheGreen (Z ω) β.1)) ∧
      (∀ T : ℝ, busemannPastSigma Bβ T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma Bβ T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      -- eqn:buselim and fixed_not: one event for each deterministic direction.
      (∀ lam : ℝ, ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          Bβ ω lam .minus = Bβ ω lam .plus ∧
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
      -- Zbeq: one joint field law, for every characterized unit-temperature representative.
      (∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W Z B →
        @IdentDistrib _ _ (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          sheBusemannGreenSigma
          (fun ω => (Bβ ω, GreensCDRP.sheGreen (Z ω) β.1))
          (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (i), itm:BuseBM. The library parameter is the variance rate.
      (∀ t lam : ℝ,
        @PathLaws.is_two_sided_brownian_with_drift _ (HermiteSobolev.completedSigma P.1)
          (fun ω => sheBusemannSpatialProfile (Bβ ω) t lam)
          (HermiteSobolev.completedMeasure P.1) (β.1 ^ 2) lam) ∧
      -- (ii), itm:SHEbuseshift: equality in law of the entire signed family.
      (∀ r z : ℝ,
        @IdentDistrib _ _ SignedCocycle
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          signedCocycleSigma Bβ (fun ω => signedCocycleShift r z (Bβ ω))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iii), itm:SHEBusereflect: reflection exchanges the one-sided signs.
      (@IdentDistrib _ _ SignedCocycle
        (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
        signedCocycleSigma Bβ (fun ω => signedCocycleReflection (Bβ ω))
        (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iv), itm:SHEBuseP0: fix the direction before taking probability.
      (∀ lam : ℝ,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
          (exceptionalSlopeEvent Bβ lam) ∧
        HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent Bβ lam) = 0) ∧
      -- (v), itm:SHEBusedichot: almost-sure dichotomy for exceptional slopes.
      ((∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalEmptyEvent Bβ) ∨
        (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent Bβ)) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        -- eqn:buselim, KH-E3: the common event covers every nonexceptional direction.
        (∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
        -- (vi), itm:SHEBusecont.
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Bβ ω lam sig q)) ∧
        -- (vii), itm:SHEBusemont, including strict separation and every nonzero edge.
        ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
          Bβ ω alpha .minus ((t,x),(t,y)) ≤ Bβ ω alpha .plus ((t,x),(t,y)) ∧
          Bβ ω alpha .plus ((t,x),(t,y)) < Bβ ω lam .minus ((t,x),(t,y)) ∧
          Bβ ω lam .minus ((t,x),(t,y)) ≤ Bβ ω lam .plus ((t,x),(t,y))) ∧
         (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (Bβ ω) →
          Bβ ω lam .minus ((t,x),(t,y)) < Bβ ω lam .plus ((t,x),(t,y))) ∧
         ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (Bβ ω) = exceptionalEdgeSlopes (Bβ ω) a) ∧
        -- (viii), itm:SHEbuseadd: there is no endpoint time ordering.
        (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
          Bβ ω lam sig ((r,x),(s,y)) + Bβ ω lam sig ((s,y),(t,z)) =
            Bβ ω lam sig ((r,x),(t,z))) ∧
        -- (ix), itm:SHEBusemontlim: either sign has the same one-sided limits.
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (Bβ ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (Bβ ω lam .plus ((s,x),(t,y))))) ∧
        -- (x), itm:SHEBuseevolve: the first endpoint is unrestricted.
        (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          let g := sheBusemannRecoveryIntegrand (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam sig) s x r t y hrt
          Integrable g ∧ Real.exp (Bβ ω lam sig ((s,x),(t,y))) = ∫ z, g z) ∧
        -- (xi), itm:conv. KH-E33: static ratio limit for the full prescribed class.
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            is_she_static_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
              (Bβ ω lam .plus) f := by
  exact exists_she_busemann_process_provider_of_deps
    she_busemann_green_reconstruction she_busemann_past_noise_of_ratio_limits
    she_scaled_busemann_events she_scaled_busemann_laws exists_borel_she_green_full_event
    ι P W hW hrecall Z hZ β

end KPZHorizon

end
