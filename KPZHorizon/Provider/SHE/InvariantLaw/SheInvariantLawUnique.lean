module

public import KPZHorizon.Provider.SHE.InvariantLaw.SheInvariantLawUniqueAux
public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheBusemannDensityTuple
public import KPZHorizon.SHE.Final.InvariantDensityPullback
public import KPZHorizon.SHE.Final.BusemannPropertyScaling
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology

namespace KPZHorizon

universe u

set_option linter.unusedVariables false in
/-- H `thm:SHE_Buse_unique`, KH-E1 and KH-E34; `eqn:Buse_invar` and the
Busemann stationarity identity provide the background law. Assuming the
pullback `exists_invariant_density_pullback` from KH-PROVE-FINAL-UNIQUE-PULLBACK,
the KH-E34 comparison shifts the Green product law for arbitrary initial
densities. Its `hVlaw` clause is that shifted comparison; `hVlim` is the shared
static limit, using fixed-slope nonexceptionality. -/
theorem she_invariant_law_unique_provider_of_deps
    (h_exists_invariant_density_pullback : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (G : Ω → C(ℝ, Fin k → ℝ)) (hG : Measurable G)
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      ∃ f ∈ staticInitialDataClass (lam i), ∀ x : ℝ, G ω x i = (f x : ℝ))
    (hindep : Indep (MeasurableSpace.comap G inferInstance)
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W₀ (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W₀ Z₀ B),
    let isRatio (K : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
        (f : C(ℝ, Fin k → ℝ)) (s t : ℝ) (hst : s < t) (u : C(ℝ, Fin k → ℝ)) :=
      ∀ (y : ℝ) (i : Fin k),
        let num := fun x : ℝ => f x i * K ⟨(s, x, t, y), hst⟩
        let den := fun x : ℝ => f x i * K ⟨(s, x, t, 0), hst⟩
        Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
          u y i = (∫ x, num x) / (∫ x, den x)
    let S := NullMeasurableSpace HermiteSobolev.HDual P.1 × C(ℝ, Fin k → ℝ)
    let P₀ : Measure (NullMeasurableSpace HermiteSobolev.HDual P.1) :=
      HermiteSobolev.completedMeasure P.1
    let Q : Measure S := P₀.prod (μ.map G)
    ∃ V : Set.Ioi (0 : ℝ) → S → C(ℝ, Fin k → ℝ),
      (∀ t, AEMeasurable (V t) Q) ∧
      (∀ᵐ p ∂Q, ∀ t : Set.Ioi (0 : ℝ),
        isRatio (sheUnitTemperatureGreen (Z₀ p.1) β.1 β.2)
          p.2 (-t.1) 0 (neg_lt_zero.mpr t.2) (V t p)) ∧
      (∀ (t : Set.Ioi (0 : ℝ)) (U : Ω → C(ℝ, Fin k → ℝ)),
        AEMeasurable U μ →
        (∀ᵐ ω ∂μ, isRatio (GreensCDRP.sheGreen (Z ω) β.1) (G ω) 0 t.1 t.2 (U ω)) →
          IdentDistrib U (V t) μ Q) ∧
      ∀ᵐ p ∂Q, Tendsto
        (fun n : ℕ => V ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one⟩ p)
        atTop
        (𝓝 (sheBusemannDensityTuple β lam (B p.1))))
    {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PathLaws.Queues.PositiveTemperature) (k : ℕ) (_hk : 0 < k) (lam : Fin k → ℝ)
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
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W₀ Z₀ B →
          @IdentDistrib Ω HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
            inferInstance (HermiteSobolev.completedSigma P.1) inferInstance
            G (fun ω => sheBusemannDensityTuple β lam (B ω))
            μ (HermiteSobolev.completedMeasure P.1) := by
  -- Realize the original tuple and retain its invariant ratio laws.
  obtain ⟨G, hG, hGeq, hGlaw⟩ :=
    exists_invariant_tuple_realization μ W hW Z hZ β k lam g hg hclass hstat
  refine ⟨G, hG, hGeq, ?_⟩
  intro B hB
  have hGclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      ∃ f ∈ staticInitialDataClass (lam i), ∀ x : ℝ, G ω x i = (f x : ℝ) := by
    filter_upwards [hGeq, hclass] with ω heq hc
    intro i
    exact ⟨g ω i, hc i, fun x => heq x i⟩
  have hGindep : Indep (MeasurableSpace.comap G inferInstance)
      (GreensCDRP.noiseSigma μ W 0 ⊤ (EReal.coe_lt_top 0)) μ :=
    indep_continuous_tuple_of_ae_eq μ _ _ G hindep hGeq
  -- The Green shift compares arbitrary-density forward laws to pullback laws;
  -- fixed-slope nonexceptionality gives their shared static limit.
  obtain ⟨V, hVm, _, hVlaw, hVlim⟩ :=
    h_exists_invariant_density_pullback μ W hW Z hZ β k lam G hG hGclass hGindep
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B hB
  obtain ⟨U, hUm, hUratio⟩ :=
    exists_normalized_she_tuple_of_mem_static_initial_data_class μ W hW Z hZ β k lam g hg hclass
  let T (n : ℕ) : Set.Ioi (0 : ℝ) :=
    ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one⟩
  let S := NullMeasurableSpace HermiteSobolev.HDual P.1 × C(ℝ, Fin k → ℝ)
  let : MeasurableSpace S := @Prod.instMeasurableSpace _ _
    (HermiteSobolev.completedSigma P.1) inferInstance
  let Q : Measure S := @Measure.prod _ _ (HermiteSobolev.completedSigma P.1)
    inferInstance (HermiteSobolev.completedMeasure P.1) (μ.map G)
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  let : IsProbabilityMeasure Q := by
    dsimp [Q]
    exact Measure.prod.instIsProbabilityMeasure _ _
  have hconst (n : ℕ) : IdentDistrib G (V (T n)) μ Q := by
    have hUr : ∀ᵐ ω ∂μ, is_she_tuple_evolution (Z ω) β (g ω) (T n).1 (U (T n) ω) := by
      filter_upwards [hUratio] with ω hω
      exact hω (T n)
    have hUG := hGlaw (T n).1 (T n).2 (U (T n)) hUr
    have hratio : ∀ᵐ ω ∂μ, ∀ (y : ℝ) (i : Fin k),
        let num := fun x : ℝ => G ω x i * GreensCDRP.sheGreen (Z ω) β.1 ⟨(0,x,(T n).1,y),(T n).2⟩
        let den := fun x : ℝ => G ω x i * GreensCDRP.sheGreen (Z ω) β.1 ⟨(0,x,(T n).1,0),(T n).2⟩
        Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
          U (T n) ω y i = (∫ x, num x) / (∫ x, den x) := by
      filter_upwards [hUratio, hGeq] with ω hω heq
      intro y i
      obtain ⟨h₀, hᵧ, hi, hj, hp, hq, hval⟩ := hω (T n) y i
      simpa only [heq] using And.intro hi (And.intro hj (And.intro hp (And.intro hq hval)))
    exact hUG.symm.trans (hVlaw (T n) (U (T n)) (hUm (T n)) hratio)
  -- Constant forward laws converge to the common pullback limit.
  have hlimit := identDistrib_of_constant_laws_ae_limit μ Q G
    (fun n => V (T n)) (fun p : S => sheBusemannDensityTuple β lam (B p.1))
    (fun n => hVm (T n)) hVlim hconst
  -- Evaluate the measurable cocycle at each scaled endpoint.
  have hmB : @Measurable HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance
      (fun ω => sheBusemannDensityTuple β lam (B ω)) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    apply Measurable.of_eval
    intro i
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (lam i / β.1 ^ 2) .plus) :=
      Measurable.of_comap_le (le_iSup_of_le _ (le_iSup_of_le .plus le_rfl))
    exact (((ContinuousMap.measurable_eval _).comp (hev.comp hB.1)).exp)
  -- Project the product-space limit back to the canonical noise law.
  have hproj : @IdentDistrib S HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
      (inferInstance : MeasurableSpace S) (HermiteSobolev.completedSigma P.1) inferInstance
      (fun p : S => sheBusemannDensityTuple β lam (B p.1))
      (fun ω => sheBusemannDensityTuple β lam (B ω)) Q (HermiteSobolev.completedMeasure P.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    have hp : MeasurePreserving (Prod.fst : S → HermiteSobolev.HDual) Q
        (HermiteSobolev.completedMeasure P.1) := measurePreserving_fst
    have hi : IdentDistrib (Prod.fst : S → HermiteSobolev.HDual) id Q
        (HermiteSobolev.completedMeasure P.1) :=
      ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, by exact hp.map_eq.trans (Measure.map_id (μ := HermiteSobolev.completedMeasure P.1)).symm⟩
    exact hi.comp hmB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  exact hlimit.trans hproj

/-- H Theorem 3.3, `thm:SHE_Buse_unique`, with KH-E1 and KH-E34. The invariant
pinned density tuple has the joint positive Busemann law. The comparison in
`she_invariant_law_unique_provider_of_deps` uses
`exists_invariant_density_pullback_of_deps` with `she_scaled_busemann_static_limit`. -/
theorem she_invariant_law_unique_provider {Ω : Type u} [MeasurableSpace Ω]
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
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W₀ Z₀ B →
          @IdentDistrib Ω HermiteSobolev.HDual C(ℝ, Fin k → ℝ)
            inferInstance (HermiteSobolev.completedSigma P.1) inferInstance
            G (fun ω => sheBusemannDensityTuple β lam (B ω))
            μ (HermiteSobolev.completedMeasure P.1) := by
  -- The scaled static limit supplies the almost-sure convergence in the density pullback.
  exact she_invariant_law_unique_provider_of_deps
    (@exists_invariant_density_pullback_of_deps she_scaled_busemann_static_limit)
    μ W hW Z hZ β k _hk lam g hg hclass hpin hindep hstat ι P W₀ hW₀ hrecall Z₀ hZ₀

end KPZHorizon

end
