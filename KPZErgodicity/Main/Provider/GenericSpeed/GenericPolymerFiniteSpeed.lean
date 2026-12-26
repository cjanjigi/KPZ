module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericBusemannReadout
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericCocycle
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedEventsTailMeasurable
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericPolymerExtendedSpeedExists
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerTailNullIff
public import KPZErgodicity.Main.GenericSpeed.TailBusemannThresholdsWired
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
import HermiteSobolev.Space.Inclusion
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Setting.Provider.RnFieldRegular
import PathLaws.Brownian.MeasureTransport
import PathLaws.LastPassage.BrownianStationaryIncrementGaussian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace KPZErgodicity

universe u

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

-- Specialize the fixed-slope spatial law to the centered unit edge.
private theorem busemann_centered_unit_edge_hasLaw
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) (sig : BusemannSign) :
    @HasLaw HermiteSobolev.HDual ℝ (HermiteSobolev.completedSigma P.1) _
      (fun ω => B ω lam sig ((0, 0), (0, -1)) - lam * (-1))
      (gaussianReal 0 1) (HermiteSobolev.completedMeasure P.1) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  obtain ⟨BM, ⟨hprob, hBM⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hprob
  have hstd : PathLaws.IsTwoSidedBrownianReal (fun f : C(ℝ, ℝ) => f) BM :=
    (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM id).2 hBM
  let F : C(ℝ × ℝ, ℝ) → ℝ := fun f => f (0, -1) - lam * (-1)
  have hF : Measurable F := (ContinuousMap.measurable_eval (0, -1)).sub measurable_const
  -- The Brownian increment law gives the centered unit-edge law.
  have hunit : HasLaw (fun f => F (brownianSpatialIncrements f lam))
      (gaussianReal 0 1) BM := by
    have h := hstd.hasLaw_increment 0 (-1)
    norm_num at h
    apply h.congr
    filter_upwards with f
    simp [F, brownianSpatialIncrements]
  -- Transfer the single evaluation through the spatial law.
  have hlaw := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.1
    0 lam sig BM hBM
  exact (hlaw.comp hF).symm.hasLaw hunit

-- The one-sided Gaussian estimate is summable at half the integer drift.
private theorem ae_eventually_unit_gaussian_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω < ((n : ℝ) + 1) / 2 := by
  let E (n : ℕ) := {ω | ((n : ℝ) + 1) / 2 ≤ X n ω}
  have hbound (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (Real.exp (-1 / 8) ^ n) := by
    have hx : 0 ≤ ((n : ℝ) + 1) / 2 := by positivity
    have ht := (measure_tails_le_of_hasLaw_gaussianReal (hX n) one_pos _ hx).1
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2
    refine ht.trans ?_
    norm_num only [NNReal.coe_one, mul_one]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hsum : Summable (fun n : ℕ => Real.exp (-1 / 8) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hfinite : (∑' n, μ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hbound)
  exact (ae_eventually_notMem hfinite).mono fun _ h => h.mono fun _ hn => lt_of_not_ge hn

-- Evaluate one unit edge at opposite integer slopes.
private theorem ae_busemann_unit_edges
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ᶠ n : ℕ in atTop,
        B ω ((n : ℝ) + 1) .minus ((0, 0), (0, -1)) < -(((n : ℝ) + 1) / 2) ∧
        (((n : ℝ) + 1) / 2) < B ω (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1)) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hleft := ae_eventually_unit_gaussian_lt (HermiteSobolev.completedMeasure P.1)
    (fun n ω => B ω ((n : ℝ) + 1) .minus ((0, 0), (0, -1)) - ((n : ℝ) + 1) * (-1))
    (fun n => busemann_centered_unit_edge_hasLaw ι P W hW hrecall Z hZ B hB
      ((n : ℝ) + 1) .minus)
  have hright := ae_eventually_unit_gaussian_lt (HermiteSobolev.completedMeasure P.1)
    (fun n ω => -(B ω (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1)) - (-((n : ℝ) + 1)) * (-1)))
    (fun n => by
      have h := gaussianReal_neg
        (busemann_centered_unit_edge_hasLaw ι P W hW hrecall Z hZ B hB
          (-((n : ℝ) + 1)) .minus)
      rw [neg_zero] at h
      apply h.congr
      filter_upwards with ω
      rfl)
  filter_upwards [hleft, hright] with ω hl hr
  filter_upwards [hl, hr] with n hln hrn
  exact ⟨by linarith only [hln], by linarith only [hrn]⟩

-- Project the common full Green law to the rational readout used by the threshold bounds.
private theorem genericCountableGreenReadout_identDistrib
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (hG : Measurable G)
    (hGval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability) :
    IdentDistrib genericCountableGreenReadout
      (fun ω => countableGreenReadout (M.green ω)) ν M.probability := by
  let R (g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) : CountableGreenReadout :=
    fun q => g ⟨((q.1.1.1 : ℝ), q.1.1.2, q.1.2.1, q.1.2.2), by
      change (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ)
      exact Rat.cast_lt.mpr q.2⟩
  have hR : Measurable R := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have h := (IdentDistrib.mk measurable_fst.aemeasurable hG.aemeasurable hlaw).comp hR
  have heq : R ∘ G = fun ω => countableGreenReadout (M.green ω) := by
    funext ω q
    exact hGval ω _
  rw [heq] at h
  exact h

-- The measurable countable event depends only on the common Green readout.
private theorem ae_generic_busemann_unit_edges
    (P : Measure HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (F : CountableGreenReadout → SignedCocycle)
    (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
    (hread : ∀ ω, B ω = F (countableGreenReadout (Z ω)))
    (ν : Measure AppendixCExtension.Gamma)
    (hlaw : IdentDistrib genericCountableGreenReadout
      (fun ω => countableGreenReadout (Z ω)) ν P)
    (hbound : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ᶠ n : ℕ in atTop,
        B ω ((n : ℝ) + 1) .minus ((0, 0), (0, -1)) < -(((n : ℝ) + 1) / 2) ∧
        (((n : ℝ) + 1) / 2) < B ω (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1))) :
    ∀ᵐ γ ∂ν, ∀ᶠ n : ℕ in atTop,
      genericBusemannReadout F γ ((n : ℝ) + 1) .minus ((0, 0), (0, -1)) <
        -(((n : ℝ) + 1) / 2) ∧
      (((n : ℝ) + 1) / 2) <
        genericBusemannReadout F γ (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1)) := by
  let S := {a : CountableGreenReadout | ∀ᶠ n : ℕ in atTop,
    F a ((n : ℝ) + 1) .minus ((0, 0), (0, -1)) < -(((n : ℝ) + 1) / 2) ∧
    (((n : ℝ) + 1) / 2) < F a (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1))}
  -- The signed cocycle sigma algebra is the product sigma algebra on slopes and signs.
  have hsigma : signedCocycleSigma = (MeasurableSpace.pi : MeasurableSpace SignedCocycle) := by
    simp only [signedCocycleSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def, ContinuousMap.measurableSpace]
  have hFpi : Measurable F := hsigma ▸ hF
  have hEval : Measurable (fun b : ContinuousCocycle => b ((0, 0), (0, -1))) :=
    ContinuousMap.measurable_eval _
  have hS : MeasurableSet S := by
    simp only [S, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall, Set.ofPred_and]
    apply MeasurableSet.iUnion; intro k
    apply MeasurableSet.iInter; intro n
    apply MeasurableSet.iInter; intro _
    exact (measurableSet_lt (hEval.comp (hFpi.eval.eval)) measurable_const).inter
      (measurableSet_lt measurable_const (hEval.comp (hFpi.eval.eval)))
  -- Completion preserves the almost-everywhere filter, so the event transfers under the readout law.
  have hae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, countableGreenReadout (Z ω) ∈ S := by
    simpa only [S, Set.mem_ofPred_eq, hread] using hbound
  change ∀ᵐ ω ∂P.completion, _ at hae
  rw [Measure.ae_completion] at hae
  exact hlaw.symm.ae_mem_snd hS hae

-- Positive mass shared by all the thresholds would bound the unit increment below.
private theorem measure_iInter_speed_events_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μroot μ μ' : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (A : ℕ → Set Ω) (b : ℝ) (a : ℕ → ℝ)
    (hnull : μroot (⋂ n, A n) = 0 ↔ μ (⋂ n, A n) = 0)
    (hbound : ∀ n, Real.exp b * μ.real (A n) ≤ Real.exp (a n) * μ'.real (A n))
    (hdecay : ∀ᶠ n : ℕ in atTop, a n < -(((n : ℝ) + 1) / 2)) :
    μroot (⋂ n, A n) = 0 := by
  by_contra hpos
  -- Tail equivalence gives the same positive lower bound on all thresholds at the comparison root.
  have hpos' := hnull.not.mp hpos
  let δ := μ.real (⋂ n, A n)
  have hδ : 0 < δ := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm fun h => hpos' ((measureReal_eq_zero_iff).mp h))
  have hlower (n : ℕ) : b + Real.log δ ≤ a n := by
    apply Real.exp_le_exp.mp
    calc
      Real.exp (b + Real.log δ) = Real.exp b * δ := by rw [Real.exp_add, Real.exp_log hδ]
      _ ≤ Real.exp b * μ.real (A n) :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.iInter_subset A n)) (Real.exp_pos _).le
      _ ≤ Real.exp (a n) * μ'.real (A n) := hbound n
      _ ≤ Real.exp (a n) := mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one
  obtain ⟨k, hk⟩ := eventually_atTop.mp hdecay
  obtain ⟨m, hm⟩ := exists_nat_gt (-2 * (b + Real.log δ))
  have hm' : (m : ℝ) ≤ (max k m : ℕ) := by exact_mod_cast le_max_right k m
  have hsmall := hk (max k m) (le_max_left k m)
  linarith only [hlower (max k m), hsmall, hm, hm']

-- Positive mass at the origin would bound the negative-edge increment above.
private theorem measure_iInter_lower_speed_events_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μroot μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (b : ℝ) (a : ℕ → ℝ)
    (hnull : μroot (⋂ n, A n) = 0 ↔ μ (⋂ n, A n) = 0)
    (hbound : ∀ n, Real.exp (a n) * μ.real (A n) ≤ Real.exp b)
    (hgrowth : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / 2 < a n) :
    μroot (⋂ n, A n) = 0 := by
  by_contra hpos
  have hpos' := hnull.not.mp hpos
  let δ := μ.real (⋂ n, A n)
  have hδ : 0 < δ := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm fun h => hpos' ((measureReal_eq_zero_iff).mp h))
  have hupper (n : ℕ) : a n ≤ b - Real.log δ := by
    apply Real.exp_le_exp.mp
    have h := hbound n
    have hsmall : Real.exp (a n) * δ ≤ Real.exp b :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (Set.iInter_subset A n))
        (Real.exp_pos _).le).trans h
    rw [Real.exp_sub, Real.exp_log hδ]
    exact (le_div_iff₀ hδ).2 hsmall
  obtain ⟨k, hk⟩ := eventually_atTop.mp hgrowth
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (b - Real.log δ))
  have hm' : (m : ℝ) ≤ (max k m : ℕ) := by exact_mod_cast le_max_right k m
  have hlarge := hk (max k m) (le_max_left k m)
  linarith only [hupper (max k m), hlarge, hm, hm']

set_option linter.unusedVariables false in
/-- Generic polymer speeds are finite as in `lm:lim<infty`. The proof assumes
`generic_polymer_extended_speed_exists_provider` (`chi6`) from KM-PROVE-MAIN-GENERIC-EXTENDED-SPEED,
`generic_polymer_tail_null_iff_provider` (`harmonic`) from KM-PROVE-MAIN-GENERIC-TAIL-NULL,
`generic_speed_tail_busemann_bounds` (`fofofo`, `b<bla`) from KM-PROVE-MAIN-SPEED-THRESHOLDS,
and `stationary_extension_green_marginal` (`UUdef`, `b379`, `pr:bfP3`) from
KM-PROVE-MAIN-GREEN-MARGINAL. -/
theorem generic_polymer_finite_speed_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_generic_polymer_extended_speed_exists_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
              {X | ∃ v : EReal, is_realized_generic_speed X v} = 1)
    (h_generic_polymer_tail_null_iff_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
              ∀ s x t y : ℝ,
                ((genericWholeLaw s (Q s x)).toMeasure G = 0 ↔
                  (genericWholeLaw t (Q t y)).toMeasure G = 0))
    (h_generic_speed_tail_busemann_bounds :
      ∀ (ι : HermiteSobolev.Inclusion) (Pnoise : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise Pnoise.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField Pnoise.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann Pnoise.1 W Z B)
        (F : CountableGreenReadout → SignedCocycle)
        (hF : @Measurable _ _ inferInstance signedCocycleSigma F)
        (hread : ∀ ω, B ω = F (countableGreenReadout (Z ω)))
        {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
        (lam : ℝ),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
          ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ t x : ℝ,
              let a := Real.exp (genericBusemannReadout F γ lam .minus ((t,0),(t,x)))
              let b := Real.exp (genericCocycle γ t 0 t x)
              let lower := fun y : ℝ =>
                (genericWholeLaw t (Q t y)).toMeasure.real (genericLowerSpeedEvent lam)
              let upper := fun y : ℝ =>
                (genericWholeLaw t (Q t y)).toMeasure.real (genericUpperSpeedEvent lam)
              (x < 0 → a * lower 0 ≤ b ∧ b * upper x ≤ a * upper 0) ∧
              (0 < x → a * upper 0 ≤ b ∧ b * lower x ≤ a * lower 0))
    (h_stationary_extension_green_marginal :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
          Measurable G ∧
          (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
            G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
          Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
            Measure.map G M.probability) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
          {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1 := by
  classical
  let : IsProbabilityMeasure ν := hν.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- Use the original-noise field and retain its measurable Green factor.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let Pnoise : HermiteSobolev.CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure Pnoise.1 := hμ.1
  obtain ⟨W, hW₀, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι Pnoise
  have hW := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider Pnoise.1 W).mp hW₀
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ Pnoise.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Pnoise W hW hrecall Z hZ
  obtain ⟨F, hF, hread⟩ := hB.2.2.1
  -- Transfer the two diverging increments through the physical Green marginal.
  obtain ⟨G, hG, hGval, hGlaw⟩ := h_stationary_extension_green_marginal M P ν hν
  have hGreen := genericCountableGreenReadout_identDistrib M ν G hG hGval hGlaw
  have hZlaw := (normalizedGreenField_identDistrib_of_whiteNoise M.probability Pnoise.1
    M.noise W M.whiteNoise hW M.green Z M.rnField hZ).comp
      (Measurable.of_eval fun _ => measurable_const.mul (ContinuousMap.measurable_eval _)
        : Measurable countableGreenReadout)
  have hdecay := ae_generic_busemann_unit_edges Pnoise.1 Z B F hF hread ν
    (hGreen.trans hZlaw) (ae_busemann_unit_edges ι Pnoise W hW hrecall Z hZ B hB)
  -- Intersect the conull events for the integer comparisons, speed existence and tail equivalence.
  choose E hEm hEone hcmp using fun lam =>
    h_generic_speed_tail_busemann_bounds ι Pnoise W hW hrecall Z hZ B hB F hF hread M P hP ν hν lam
  have hcmpPlus : ∀ᵐ γ ∂ν, ∀ n : ℕ, γ ∈ E ((n : ℝ) + 1) :=
    ae_all_iff.mpr fun n => (mem_ae_iff_prob_eq_one (hEm _)).mpr (hEone ((n : ℝ) + 1))
  have hcmpMinus : ∀ᵐ γ ∂ν, ∀ n : ℕ, γ ∈ E (-((n : ℝ) + 1)) :=
    ae_all_iff.mpr fun n => (mem_ae_iff_prob_eq_one (hEm _)).mpr (hEone (-((n : ℝ) + 1)))
  obtain ⟨L, hLm, hLone, hlimit⟩ := h_generic_polymer_extended_speed_exists_provider M P hP ν hν
  obtain ⟨N, hNm, hNone, hnull⟩ := h_generic_polymer_tail_null_iff_provider M P hP ν hν
  suffices hfinite : ∀ᵐ γ ∂ν, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
      ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
        {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1 by
    obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfinite)
    refine ⟨Aᶜ, hAm.compl, (prob_compl_eq_one_iff hAm).mpr hA0, ?_⟩
    exact fun γ hγ => not_not.mp fun h => hγ (hA h)
  filter_upwards [hdecay, hcmpPlus, hcmpMinus, (mem_ae_iff_prob_eq_one hLm).mpr hLone,
    (mem_ae_iff_prob_eq_one hNm).mpr hNone] with γ hd hp hm hL hN
  intro Q hQ t y
  -- Use `b<bla` at (0,-1) and `fofofo` at (0,0), respectively.
  let μpath := (genericWholeLaw t (Q t y)).toMeasure
  let Aminus (n : ℕ) := genericUpperSpeedEvent ((n : ℝ) + 1)
  let Aplus (n : ℕ) := genericLowerSpeedEvent (-((n : ℝ) + 1))
  have hminus := measure_iInter_speed_events_eq_zero μpath (genericWholeLaw 0 (Q 0 (-1))).toMeasure
    (genericWholeLaw 0 (Q 0 0)).toMeasure Aminus (genericCocycle γ 0 0 0 (-1))
    (fun n => genericBusemannReadout F γ ((n : ℝ) + 1) .minus ((0, 0), (0, -1)))
    (hnull γ hN Q hQ (⋂ n, Aminus n) (MeasurableSet.iInter fun n =>
      (generic_speed_events_tail_measurable_provider ((n : ℝ) + 1)).2) t y 0 (-1))
    (fun n => ((hcmp _ γ (hp n) Q hQ 0 (-1)).1 (by norm_num)).2)
    (hd.mono fun _ h => h.1)
  have hplus := measure_iInter_lower_speed_events_eq_zero μpath
    (genericWholeLaw 0 (Q 0 0)).toMeasure Aplus (genericCocycle γ 0 0 0 (-1))
    (fun n => genericBusemannReadout F γ (-((n : ℝ) + 1)) .minus ((0, 0), (0, -1)))
    (hnull γ hN Q hQ (⋂ n, Aplus n) (MeasurableSet.iInter fun n =>
      (generic_speed_events_tail_measurable_provider (-((n : ℝ) + 1))).1) t y 0 0)
    (fun n => ((hcmp _ γ (hm n) Q hQ 0 (-1)).1 (by norm_num)).1)
    (hd.mono fun _ h => h.2)
  -- An extended limit forces every corresponding threshold when it is an endpoint.
  let : NeBot (backwardPolymerTimeFilter 0) := by
    apply comap_neBot
    intro S hS
    obtain ⟨a, _, ha⟩ := atBot_basis_Iio.mem_iff.mp hS
    refine ⟨⟨min a 0 - 1, ?_, ?_⟩, ha ?_⟩
    · linarith only [min_le_right a 0]
    · linarith only [min_le_right a 0]
    · change min a 0 - 1 < a
      linarith only [min_le_left a 0]
  have hsubset : {X | ∃ v : EReal, is_realized_generic_speed X v} ≤ᵐ[μpath]
      {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hminus,
      measure_eq_zero_iff_ae_notMem.mp hplus] with X hXminus hXplus
    rintro ⟨v, hv⟩
    cases v using EReal.rec with
    | bot =>
        apply False.elim (hXminus (Set.mem_iInter.mpr fun n => ?_))
        change genericSpeedLimsup X ≤ -(((n : ℝ) + 1 : ℝ) : EReal)
        rw [genericSpeedLimsup, hv.limsup_eq]
        exact bot_le
    | coe v => exact ⟨v, hv⟩
    | top =>
        apply False.elim (hXplus (Set.mem_iInter.mpr fun n => ?_))
        change -((-((n : ℝ) + 1) : ℝ) : EReal) ≤ genericSpeedLiminf X
        rw [genericSpeedLiminf, hv.liminf_eq]
        exact le_top
  exact le_antisymm prob_le_one ((hlimit γ hL Q hQ t y) ▸ measure_mono_ae hsubset)

/-- Generic polymer speeds are finite on one full-measure event, as stated in `lm:lim<infty`.
This export applies the merged extended-speed, tail-null, threshold, and Green-marginal providers. -/
theorem generic_polymer_finite_speed_provider
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
          {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1 := by
  exact generic_polymer_finite_speed_provider_of_deps M P hP ν hν
    generic_polymer_extended_speed_exists_provider
    generic_polymer_tail_null_iff_provider
    generic_speed_tail_busemann_bounds
    stationary_extension_green_marginal

end KPZErgodicity

end
