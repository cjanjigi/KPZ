module

public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarClassification
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimitFixedSlope
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleClassCutProductLaw
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleInitialStationaryTotallyErgodic

public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassificationAux5
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureShift

@[expose] public section

namespace KPZErgodicity

section

open MeasureTheory ProbabilityTheory Filter Set
open AppendixC AppendixCExtension ErgodicTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
local instance : MeasurableSpace SignedCocycle := signedCocycleSigma

set_option linter.unusedVariables false in
private theorem identify_tuple_class_law
    (h_busemann_tuple_initial_stationary_totally_ergodic_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ),
        IsProbabilityMeasure (busemannTupleClassLaw P.1 B lam 0) ∧
        busemannTupleClassLaw P.1 B lam 0 (continuousTupleClasses n) = 1 ∧
        ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
          (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
            AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
            fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
              tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
                (HermiteSobolev.completedMeasure P.1)
                (busemannTupleClassLaw P.1 B lam 0) S ∧
          (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S)) ∧
          ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (M : SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1))
    (hMP : M.probability = HermiteSobolev.completedMeasure P.1) (hMZ : M.green = Z)
    (S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1))
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
      AppendixD.RadonQuotient => S p.1 st p.2))
    {n : ℕ} (lam : Fin n → ℝ) (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass))
    (hslopes : ∀ᵐ f ∂μ, ∀ i, has_class_log_slopes (continuousStateClass (f i)) (lam i) (lam i))
    (hstatic : ∀ i, ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam i ∈ equalSignDomain (B ω),
        ∀ g ∈ staticInitialDataClass (lam i),
          is_line_busemann_limit (Z ω) (B ω) ⟨lam i, hlam⟩ (AppendixC.stationaryDatum g))
    (hcutProvider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B)
        (n : ℕ) (lam : Fin n → ℝ) (T : ℝ),
        busemannTupleClassCutLaw P.1 Z B lam T =
          (busemannTupleClassLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T)) :
    μ.map continuousTupleClass = busemannTupleClassLaw P.1 B lam 0 := by
  classical
  let Ω := NullMeasurableSpace HermiteSobolev.HDual P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  let β := busemannTupleSampleMeasure P.1 B lam
  let L := busemannTuplePathLaw P.1 B lam
  let ν := L.map (fun p => p (0 : ℝ))
  have hclass := continuousTupleClass_measurableEmbedding n
  obtain ⟨hdom, hfull, _, hL, _, hshift, herg, _, _⟩ :=
    busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
  let := hL
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : ℝ)).aemeasurable).2 hL
  have hβ : MeasurePreserving (Subtype.val : BusemannTupleSample P.1 B lam → Ω) β M.probability := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [hMP]
    exact (map_comap_subtype_coe hdom _).trans (Measure.restrict_eq_self_of_ae_mem hfull)
  have hνclass : ν.map continuousTupleClass = busemannTupleClassLaw P.1 B lam 0 :=
    Measure.map_map hclass.measurable (measurable_pi_apply (0 : ℝ))
  have hνstationary (r : ℝ) : L.map (fun p => p r) = ν := by
    calc
      _ = (L.map (tupleTimeShift r)).map (fun p => p (0 : ℝ)) := by
        rw [Measure.map_map (measurable_pi_apply (0 : ℝ)) (hshift r).measurable]
        simp only [Function.comp_def, tupleTimeShift, zero_add]
      _ = ν := by rw [show L.map (tupleTimeShift r) = L from (hshift r).map_eq]
  -- The assumed stationary restart identifies the forward quotient path for the Busemann input.
  obtain ⟨_, _, T, hT, _, hforward, _, _⟩ :=
    h_busemann_tuple_initial_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
  have hST : T = S := by
    funext ω st q
    symm
    apply (hS ω st q (T ω st q)).mp
    rw [hMZ]
    exact ((hT ω st q (T ω st q)).mpr rfl)
  have hνerg : is_ergodic_tuple_initial M.probability S (ν.map continuousTupleClass) := by
    change _ = @tuplePathLaw Ω inferInstance (HermiteSobolev.completedMeasure P.1) n
      (busemannTupleClassLaw P.1 B lam 0) T at hforward
    rw [hST, ← hMP, ← hνclass] at hforward
    let F (p : ℝ → Fin n → State) t := continuousTupleClass (p t)
    have hF : Measurable F := Measurable.of_eval fun t => hclass.measurable.comp (measurable_pi_apply t)
    have hθ (u : ℝ) : Measurable (tupleTimeShift u : (ℝ → RadonTuple n) → ℝ → RadonTuple n) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + u)
    have hc (u : ℝ) : (fun p => F (tupleTimeShift u p)) =ᵐ[L] fun p => tupleTimeShift u (F p) :=
      ae_of_all _ fun _ => rfl
    refine ⟨L.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hL,
      fun u => (ErgodicTheory.measurePreserving_ae_factor _ _ _ F (hshift u) (hθ u) hF (hc u)).map_eq,
      (Measure.map_map (Measurable.of_eval fun t : ℝ≥0 => measurable_pi_apply (t : ℝ)) hF).trans
        hforward, ?_⟩
    intro A hA hI
    have he := ErgodicTheory.ergodic_ae_factor _ _ _ F (herg 1 one_ne_zero) (hθ 1) hF (hc 1)
    rcases he.quasiErgodic.ae_mem_or_ae_notMem₀ hA.nullMeasurableSet (Filter.eventuallyEqSet_iff.mpr (hI 1)) with h | h
    · exact Or.inr ((mem_ae_iff_prob_eq_one hA).mp h)
    · exact Or.inl (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h)
  -- Construct one generic extension from the stationary correlated tuple.
  obtain ⟨η, hηprob, hη, _⟩ := exists_stationary_tuple_extension M μ S hS hSm hμ
  let := hηprob
  obtain ⟨_, hsample, hsampleMap, _⟩ := sample_probability_provider M
  let := hsample
  have hstaticAE : ∀ᵐ ω ∂M.probability, ∀ i, ∃ hlam : lam i ∈ equalSignDomain (B ω),
      ∀ g ∈ staticInitialDataClass (lam i),
        is_line_busemann_limit (Z ω) (B ω) ⟨lam i, hlam⟩ (AppendixC.stationaryDatum g) := by
    rw [hMP]
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
    exact ae_all_iff.mpr fun i => by
      obtain ⟨E, hE, hmass, hlim⟩ := hstatic i
      have ha : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
        (mem_ae_iff_prob_eq_one hE).mpr hmass
      exact ha.mono hlim
  have hbase : MeasurePreserving (fun p : TupleSample M n => p.1.1)
      ((sampleProbability M).prod μ) M.probability :=
    (⟨measurable_subtype_coe, hsampleMap⟩ : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability).comp measurePreserving_fst
  -- Use all the static estimates on a common event and normalize each representative.
  have hstaticTuple : ∀ᵐ p ∂(sampleProbability M).prod μ, ∀ i,
      ∃ h : lam i ∈ equalSignDomain (B p.1.1),
        is_line_busemann_limit (M.green p.1.1) (B p.1.1) ⟨lam i, h⟩
          (AppendixC.stationaryDatum (positiveStaticProfile (p.2 i).1)) := by
    filter_upwards [hbase.quasiMeasurePreserving.ae hstaticAE,
      Measure.quasiMeasurePreserving_snd.ae hslopes] with p hp hf
    intro i
    obtain ⟨h, hg⟩ := hp i
    rw [hMZ]
    exact ⟨h, hg _ (staticInitialDataClass_of_equal_class_log_slopes (p.2 i) (lam i) (hf i))⟩
  -- Compare joint compact-box laws for the generic and stationary Busemann restarts.
  have hboxes (m : ℝ) (hm : 0 < m) (r : ScalarRatioRestart m) :
      ((sampleProbability M).prod μ).map (expTupleWindow r ∘ tupleJointS M r.1) =
        ((sampleProbability M).prod ν).map (expTupleWindow r ∘ tupleJointS M r.1) := by
    rw [← generic_box_restart M μ η hη r, tuple_box_limit M μ B hB.1 lam hstaticTuple η hη m hm,
      busemann_box_restart P.1 W hW Z hZ B hB M hMP hMZ lam r hβ
        (hcutProvider ι P W hW hrecall Z hZ B hB n lam r.1), hνstationary]
  -- Read the time-zero profiles from the boxes and exhaust all spatial arguments.
  let f (u : Fin n → State) i (x : ℚ) := (u i).1.1 x
  have hf : MeasurableEmbedding f := by
    let : PolishSpace State := normalized_profile_polish.1
    exact (continuous_pi fun i => continuous_pi fun q => continuous_profile_value_provider.comp
      ((continuous_subtype_val.comp (continuous_apply i)).prodMk continuous_const)).measurableEmbedding
        (fun _ _ h => funext fun i => measurableEmbedding_stateRationalCoordinates.injective (congrFun h i))
  let clip (k : ℕ) (x : ℚ) : ℝ := max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) x)
  let F (k : ℕ) (u : Fin n → State) i (x : ℚ) := (u i).1.1 (clip k x)
  have hF (k : ℕ) : Measurable (F k) := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    continuous_profile_value_provider.measurable.comp
      (((continuous_subtype_val.measurable.comp (measurable_pi_apply i))).prodMk measurable_const)
  have hmaps (k : ℕ) : μ.map (F k) = ν.map (F k) := by
    let m : ℝ := (k : ℝ) + 1
    have hm : 0 < m := by dsimp [m]; positivity
    let r : ScalarRatioRestart m := ⟨-m - 1, by linarith⟩
    let q (x : ℚ) : ScalarRatioWindow m := ⟨((0, 0), (0, clip k x)), by
      refine ⟨by simpa using hm.le, by simpa using hm.le, by simpa using hm.le, abs_le.mpr ?_⟩
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
    let R (p : Fin n → C(ScalarRatioWindow m, ℝ)) i x := p i (q x)
    have hR : Measurable R := Measurable.of_eval fun i => Measurable.of_eval fun x =>
      (ContinuousMap.measurable_eval (q x)).comp (measurable_pi_apply i)
    have h0 : r.1 < 0 := by dsimp [r]; linarith
    let A (p : TupleSample M n) i := sols M r.1 ⟨0, h0.le⟩ p.1 (p.2 i)
    have hA : Measurable A := measurable_tuple_sols_at M n _ _
    have hread : (R ∘ expTupleWindow r) ∘ tupleJointS M r.1 = F k ∘ A := by
      funext p i x
      exact (sols_eq_exp_bS M r.1 ⟨0, h0.le⟩ p.1 (p.2 i) (clip k x)).symm
    have h := congrArg (Measure.map R) (hboxes m hm r)
    simp only [Measure.map_map hR ((expTupleWindow_measurable r).comp (tupleJointS_measurable M _ n)),
      ← Function.comp_assoc, hread, ← Measure.map_map (hF k) hA] at h
    have hμr : Measure.map A ((sampleProbability M).prod μ) = μ :=
      stationary_tuple_sols_marginal M S hS hSm μ hμ _ _ h0
    have hνr : Measure.map A ((sampleProbability M).prod ν) = ν :=
      stationary_tuple_sols_marginal M S hS hSm ν hνerg _ _ h0
    rw [hμr, hνr] at h
    exact h
  have hlim (u : Fin n → State) : Tendsto (fun k => F k u) atTop (𝓝 (f u)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
    have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop |(x : ℝ)|)] with k hk
    obtain ⟨hl, hr⟩ := abs_le.mp hk
    change (u i).1.1 x = (u i).1.1 (max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) x))
    rw [min_eq_right hr, max_eq_right hl]
  let pμ : ProbabilityMeasure (Fin n → State) := ⟨μ, inferInstance⟩
  let pν : ProbabilityMeasure (Fin n → State) := ⟨ν, inferInstance⟩
  let : MetricSpace (Fin n → ℚ → ℝ) := TopologicalSpace.metrizableSpaceMetric _
  have hreadout := map_eq_of_ae_tendsto_of_map_eq pμ pν F F f f hF hF
    hf.measurable hf.measurable (fun k => Subtype.ext (hmaps k))
    (ae_of_all μ hlim) (ae_of_all ν hlim)
  have hstate : μ = ν := hf.map_injective (congrArg ProbabilityMeasure.toMeasure hreadout)
  rw [hstate, hνclass]

-- Preserve the binder names inside the approved dependency signatures.
set_option linter.unusedVariables false in
/-- In `thm:inv-n.ii` the scalar marginals give finite slopes, and a joint
restart with a single future Green field identifies the full tuple law.
This core assumes `ergodic_scalar_classification_provider` from
`KM-PROVE-MAIN-SCALAR-CLASS`, `static_busemann_limit_fixed_slope_provider`
from `KM-PROVE-MAIN-STATIC-FIXED`, `busemann_tuple_class_cut_product_law_provider`
from `KM-PROVE-MAIN-TUPLE-CLASS-CUT`, and
`busemann_tuple_initial_stationary_totally_ergodic_provider` from
`KM-PROVE-MAIN-TUPLE-INITIAL`. -/
theorem ergodic_tuple_classification_provider_of_deps
    (h_busemann_tuple_initial_stationary_totally_ergodic_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ),
        IsProbabilityMeasure (busemannTupleClassLaw P.1 B lam 0) ∧
        busemannTupleClassLaw P.1 B lam 0 (continuousTupleClasses n) = 1 ∧
        ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
          (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
            AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
            fun t : ℝ≥0 => continuousTupleClass (p t)) (busemannTuplePathLaw P.1 B lam) =
              tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
                (HermiteSobolev.completedMeasure P.1)
                (busemannTupleClassLaw P.1 B lam 0) S ∧
          (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S)) ∧
          ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r)
            (tuplePathLaw (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
              (HermiteSobolev.completedMeasure P.1)
              (busemannTupleClassLaw P.1 B lam 0) S))
    (h_ergodic_scalar_classification_provider :
      ∀ {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
        (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q),
        ∃ S : QuotientEvolution Ω,
          (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
          (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
          ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
            is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
            ν = Measure.dirac cemeteryClass ∨
              (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
                (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
                ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
                  am = ap ∧ ν = brownianClassLaw Q am)))
    (h_static_busemann_limit_fixed_slope_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          HermiteSobolev.completedMeasure P.1 E = 1 ∧
          ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
            ∀ g ∈ staticInitialDataClass lam,
              is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g))
    (h_busemann_tuple_class_cut_product_law_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B)
        (n : ℕ) (lam : Fin n → ℝ) (T : ℝ),
        busemannTupleClassCutLaw P.1 Z B lam T =
          (busemannTupleClassLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannTupleClassLaw P.1 B am 0) := by
  classical
  let Ω := NullMeasurableSpace HermiteSobolev.HDual P.1
  -- Retain the given noise, probability, and Green field in the completed SHE model.
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨v, hv, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι U
  let V : HermiteSobolev.TestActions ι U := ⟨v, hv⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.exists_unique_dual_automorphisms_provider ι U V
  have hwhite := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W).mpr hW
  obtain ⟨_, _, _, M₀, _, _, hMP, hMW, _, _, _, _, _, _, _, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U V P W G hwhite hrecall hG
  let M : SHEModel Ω := { M₀ with
    green := Z
    rnField := by
      rw [hMP, hMW]
      exact GreensCDRP.isNormalizedGreenField_completion hZ }
  have hprob : M.probability = HermiteSobolev.completedMeasure P.1 := hMP
  let : IsProbabilityMeasure M.probability := M.isProbability
  obtain ⟨Q, ⟨hQprob, hQ⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure Q := hQprob
  have hBM := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q _).mpr hQ
  -- The dependency binders are universe-polymorphic. Lift the same samples,
  -- then transport the scalar action back to the actual completed noise space.
  obtain ⟨N, hNprob, hNgreen⟩ := exists_sheModel_ulift M
  obtain ⟨T, hT, hTm, hscalar⟩ := h_ergodic_scalar_classification_provider N Q hBM
  let S : QuotientEvolution Ω := fun ω => T (ULift.up ω)
  have hS (ω : Ω) (st : ForwardTimes) (q q' : AppendixD.RadonQuotient) :
      is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q' := by
    have ht := hT (ULift.up ω) st q q'
    rw [hNgreen] at ht
    exact ht
  have hSm (st : ForwardTimes) :
      Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2) :=
    (hTm st).comp (measurable_up.prodMap measurable_id)
  refine ⟨S, hS, hSm, ?_⟩
  intro ν hνprob hν hne
  have hνM : is_ergodic_tuple_initial M.probability S ν := hprob.symm ▸ hν
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  -- Project the stationary ergodic path law without changing its evolution.
  have hcoordinate (i : Fin n) :
      (ν.map fun q => q i) continuousClasses = 1 ∧
      ∃ am ap : ℝ, am ≤ ap ∧
        (∀ᵐ q ∂(ν.map fun q => q i), has_class_log_slopes q am ap) ∧
        ((am ≠ -ap ∨ am = 0 ∧ ap = 0) → am = ap) := by
    let νi := ν.map fun q => q i
    let : IsProbabilityMeasure νi :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 hνprob
    have hνi := ergodic_tuple_initial_coordinate S hSm hνM i
    have hνne : νi ≠ Measure.dirac cemeteryClass := by
      intro he
      have hz : νi {cemeteryClass} = 0 :=
        (Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton cemeteryClass)).trans (hne i)
      have hone : (Measure.dirac cemeteryClass) {cemeteryClass} = 1 := Measure.dirac_apply_of_mem (Set.mem_singleton _)
      rw [he, hone] at hz
      exact one_ne_zero hz
    let ν₁ := singletonClassLaw νi
    let : IsProbabilityMeasure ν₁ := (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun (_ : Fin 1) => measurable_id).aemeasurable).2 inferInstance
    let : IsProbabilityMeasure N.probability := N.isProbability
    have hNLaw := (ergodic_tuple_initial_iff_of_measurePreserving hNprob S T hSm
      (fun ω st q => show T ω st q = T (ULift.up ω.down) st q from rfl) ν₁).mpr hνi
    obtain ⟨hci, _, _, _⟩ := stationary_quotient_lift_continuous M S hS hSm νi hνi hνne
    rcases hscalar νi inferInstance hNLaw with hbad | ⟨_, am, ap, hord, hsl, hident⟩
    · exact (hνne hbad).elim
    · exact ⟨hci, am, ap, hord, hsl, fun h => (hident h).1⟩
  -- Intersect the coordinate support and slope events under the joint law.
  let e : (Fin n → State) → RadonTuple n := continuousTupleClass
  have he := continuousTupleClass_measurableEmbedding n
  have hrange : Set.range e = continuousTupleClasses n := by
    ext q
    constructor
    · rintro ⟨f, rfl⟩ i
      exact ⟨f i, rfl⟩
    · intro hq
      choose f hf using hq
      exact ⟨f, funext hf⟩
  have hqmp (i : Fin n) :
      Measure.QuasiMeasurePreserving (fun q : RadonTuple n => q i) ν (ν.map fun q => q i) :=
    ⟨measurable_pi_apply i, Measure.AbsolutelyContinuous.rfl⟩
  have hcont : ∀ᵐ q ∂ν, q ∈ continuousTupleClasses n := by
    change ∀ᵐ q ∂ν, ∀ i, q i ∈ continuousClasses
    apply ae_all_iff.mpr
    intro i
    let : PolishSpace State := normalized_profile_polish.1
    have hm : MeasurableSet continuousClasses :=
      (continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass).measurableSet_range
    let : IsProbabilityMeasure (ν.map fun q => q i) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 hνprob
    have ha : ∀ᵐ q ∂(ν.map fun q => q i), q ∈ continuousClasses :=
      (mem_ae_iff_prob_eq_one hm).mpr (hcoordinate i).1
    exact (hqmp i).ae ha
  choose am ap hord hsl hident using fun i => (hcoordinate i).2
  have hslopes : ∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i) :=
    ae_all_iff.mpr fun i => (hqmp i).ae (hsl i)
  refine ⟨(mem_ae_iff_prob_eq_one (hrange ▸ he.measurableSet_range)).mp hcont,
    am, ap, hord, hslopes, ?_⟩
  intro hbranch
  have heq (i : Fin n) : am i = ap i := hident i (hbranch i)
  refine ⟨heq, ?_⟩
  -- Lift the whole correlated tuple through the measurable continuous class map.
  let μ := ν.comap e
  have hmap : μ.map e = ν :=
    (he.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (hrange.symm ▸ hcont))
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mp (hmap.symm ▸ hνprob)
  have hinit : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass) := hmap.symm ▸ hνM
  have hμslopes : ∀ᵐ f ∂μ, ∀ i, has_class_log_slopes (continuousStateClass (f i)) (am i) (am i) := by
    have hp : MeasurePreserving e μ ν := ⟨he.measurable, hmap⟩
    filter_upwards [hp.quasiMeasurePreserving.ae hslopes] with f hf
    intro i
    exact (heq i).symm ▸ hf i
  -- Use one fixed-slope event per deterministic slope and one joint cut law.
  rw [← hmap]
  exact identify_tuple_class_law h_busemann_tuple_initial_stationary_totally_ergodic_provider
    ι P W hW hrecall Z hZ B hB M hprob rfl S hS hSm am μ
    hinit hμslopes (fun i => h_static_busemann_limit_fixed_slope_provider ι P W hW hrecall Z hZ B hB (am i))
    h_busemann_tuple_class_cut_product_law_provider


/-- The ergodic tuple classification, `thm:inv-n`. -/
theorem ergodic_tuple_classification_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannTupleClassLaw P.1 B am 0) := by
  exact ergodic_tuple_classification_provider_of_deps.{0}
    busemann_tuple_initial_stationary_totally_ergodic_provider
    ergodic_scalar_classification_provider
    static_busemann_limit_fixed_slope_provider
    busemann_tuple_class_cut_product_law_provider
    ι P W hW hrecall Z hZ B hB n

end
end KPZErgodicity
