module

public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedCutoff
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericCocycle
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericRatioExpectationSameTime
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology
universe u

-- The non-strict Green crossing conditions form a closed event on the field.
private theorem crossing_closed : IsClosed {g : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) |
    ∀ (s t : ℝ) (hst : s < t) (v w x y : ℝ), v < w → x < y →
      g ⟨(s,v,t,x), hst⟩ * g ⟨(s,w,t,y), hst⟩ ≥
        g ⟨(s,w,t,x), hst⟩ * g ⟨(s,v,t,y), hst⟩} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter; intro s
  apply isClosed_iInter; intro t
  apply isClosed_iInter; intro hst
  apply isClosed_iInter; intro v
  apply isClosed_iInter; intro w
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro y
  apply isClosed_iInter; intro hvw
  apply isClosed_iInter; intro hxy
  exact isClosed_le ((continuous_eval_const _).mul (continuous_eval_const _))
    ((continuous_eval_const _).mul (continuous_eval_const _))

-- Transfer the physical crossing event through the full Green marginal.
private theorem crossing_ae
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma) [IsProbabilityMeasure ν]
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (hG : Measurable G)
    (hGval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability) :
    ∀ᵐ γ ∂ν, ∀ (s t : ℝ) (hst : s < t) (v w x y : ℝ), v < w → x < y →
      γ.1 ⟨(s,w,t,x), hst⟩ * γ.1 ⟨(s,v,t,y), hst⟩ ≤
        γ.1 ⟨(s,v,t,x), hst⟩ * γ.1 ⟨(s,w,t,y), hst⟩ := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  obtain ⟨E, hEm, hE, hc⟩ := green_crossing_provider M.probability M.noise
    M.whiteNoise M.green M.rnField
  let S : Set C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
    {g | ∀ (s t : ℝ) (hst : s < t) (v w x y : ℝ), v < w → x < y →
      g ⟨(s,w,t,x), hst⟩ * g ⟨(s,v,t,y), hst⟩ ≤
        g ⟨(s,v,t,x), hst⟩ * g ⟨(s,w,t,y), hst⟩}
  have hSm : MeasurableSet S := crossing_closed.measurableSet
  have hsub : E ⊆ G ⁻¹' S := by
    intro ω hω s t hst v w x y hvw hxy
    obtain ⟨qv, qw, hqv, hqw, hlt⟩ := hc ω hω x y hxy s t hst v w hvw
    rcases hqv with ⟨_, _, hpv, rfl⟩
    rcases hqw with ⟨_, _, hpw, rfl⟩
    have hmul := (div_lt_div_iff₀ hpv hpw).mp hlt
    simp only [hGval]
    simpa only [mul_comm] using hmul.le
  have hmass : Measure.map G M.probability S = 1 := by
    rw [Measure.map_apply hG hSm]
    exact le_antisymm (by simpa only [measure_univ] using measure_mono (μ := M.probability) (Set.subset_univ (G ⁻¹' S))) (hE ▸ measure_mono hsub)
  have hmass' : ν ((fun γ : AppendixCExtension.Gamma => γ.1) ⁻¹' S) = 1 := by
    rw [← Measure.map_apply measurable_fst hSm, hlaw]
    exact hmass
  exact (mem_ae_iff_prob_eq_one (measurable_fst hSm)).mpr hmass'

/-- The `M7800` cutoff inequality, assuming the same-time expectation from
`KM-PROVE-MAIN-SAME-TIME-EXPECTATION` and the Green marginal from
`KM-PROVE-MAIN-GREEN-MARGINAL`. -/
theorem generic_speed_cutoff_inequality_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_same_time : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (_hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x : ℝ) (r : GenericRatioTime γ t t 0),
          Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
          (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
            Real.exp (genericCocycle γ t 0 t x))
    (h_green_marginal : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
      Measurable G ∧
      (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
        G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
      Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
        Measure.map G M.probability) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x lam : ℝ), x < 0 → ∀ eps : ℚ, 0 < eps →
          ∀ r : GenericRatioTime γ t t 0,
            Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
            genericPointRatio γ t x t 0 r (-(lam + (eps : ℝ)) * r.1) *
                (genericWholeLaw t (Q t 0)).toMeasure.real
                  (genericLowerSpeedCutoff lam (eps : ℝ) r.1) ≤
              (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) ∧
            (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
              Real.exp (genericCocycle γ t 0 t x) := by
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨G, hG, hGval, hlaw⟩ := h_green_marginal M P ν hν
  obtain ⟨E, hEm, hE, hsame⟩ := h_same_time M P hP ν hν
  have hc := crossing_ae M ν G hG hGval hlaw
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  refine ⟨E ∩ Nᶜ, hEm.inter hNm.compl, ?_, ?_⟩
  · have hEc : ν Eᶜ = 0 := (prob_compl_eq_zero_iff hEm).mpr hE
    apply (prob_compl_eq_zero_iff (hEm.inter hNm.compl)).mp
    rw [Set.compl_inter, compl_compl]
    exact measure_union_null hEc hN
  intro γ hγ
  obtain ⟨hpos, hexpect⟩ := hsame γ hγ.1
  refine ⟨hpos, ?_⟩
  intro Q hQ t x lam hx eps _heps r
  obtain ⟨hint, heq⟩ := hexpect Q hQ t x r
  refine ⟨hint, ?_, heq⟩
  have hcross := not_not.mp (fun hn => hγ.2 (hNsub hn))
  -- Compare the ratio at the path position with its value at the cutoff.
  let a : ℝ := -(lam + (eps : ℝ)) * r.1
  let c : ℝ := genericPointRatio γ t x t 0 r a
  have hcpos : 0 < c := div_pos (hpos r.1 t r.2.1 a x) (hpos r.1 t r.2.2.1 a 0)
  have hnonneg (X : BackwardPolymerPath t) : 0 ≤ genericRatioMartingale γ t x t 0 r X := by
    exact (div_pos (hpos r.1 t r.2.1 _ x) (hpos r.1 t r.2.2.1 _ 0)).le
  have hpoint (z : ℝ) (hz : z ≤ a) : c ≤ genericPointRatio γ t x t 0 r z := by
    by_cases hza : z = a
    · simp only [hza, le_refl, c]
    · have hza' : z < a := lt_of_le_of_ne hz hza
      have hh := hcross r.1 t r.2.1 z a x 0 hza' hx
      apply (div_le_div_iff₀ (hpos r.1 t r.2.2.1 a 0)
        (hpos r.1 t r.2.2.1 z 0)).2
      change γ.1 ⟨(r.1,a,t,x), r.2.1⟩ * γ.1 ⟨(r.1,z,t,0), r.2.2.1⟩ ≤
        γ.1 ⟨(r.1,z,t,x), r.2.1⟩ * γ.1 ⟨(r.1,a,t,0), r.2.2.1⟩
      exact hh
  -- The cutoff lies in the measurable one-time evaluation event.
  let B : Set C(ℝ, ℝ) := {X | X r.1 ≤ a}
  have hBm : MeasurableSet B := isClosed_le (continuous_eval_const _) continuous_const |>.measurableSet
  have hwhole : Measurable (genericWholePath t) := by
    exact (ContinuousMap.continuous_precomp _).measurable
  let A : Set (BackwardPolymerPath t) := (genericWholePath t) ⁻¹' B
  have hAm : MeasurableSet A := hwhole hBm
  have hsub : genericLowerSpeedCutoff lam (eps : ℝ) r.1 ⊆ B := by
    intro X hX
    exact hX.2
  have hmeasure : (genericWholeLaw t (Q t 0)).toMeasure.real
      (genericLowerSpeedCutoff lam (eps : ℝ) r.1) ≤ (Q t 0).toMeasure.real A := by
    calc
      _ ≤ (genericWholeLaw t (Q t 0)).toMeasure.real B := measureReal_mono hsub
      _ = (Q t 0).toMeasure.real A := by
        rw [measureReal_def, measureReal_def, genericWholeLaw,
          ProbabilityMeasure.toMeasure_map, Measure.map_apply hwhole hBm]
  -- Integrate the pointwise lower bound and use nonnegativity off the event.
  have hbound : ∀ X ∈ A, c ≤ genericRatioMartingale γ t x t 0 r X := by
    intro X hX
    apply hpoint
    change X ⟨r.1, r.2.2.1.le⟩ ≤ a
    change (genericWholePath t X) r.1 ≤ a at hX
    change X ⟨min r.1 t, min_le_right r.1 t⟩ ≤ a at hX
    simpa only [min_eq_left r.2.2.1.le] using hX
  calc
    c * (genericWholeLaw t (Q t 0)).toMeasure.real
        (genericLowerSpeedCutoff lam (eps : ℝ) r.1) ≤ c * (Q t 0).toMeasure.real A :=
      mul_le_mul_of_nonneg_left hmeasure hcpos.le
    _ = ∫ X, A.indicator (fun _ => c) X ∂(Q t 0).toMeasure := by
      rw [integral_indicator_const c hAm, smul_eq_mul, mul_comm]
    _ ≤ ∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure := by
      apply integral_mono ((integrable_const c).indicator hAm) hint
      intro X
      by_cases hX : X ∈ A
      · simpa only [Set.indicator_of_mem hX] using hbound X hX
      · simpa only [Set.indicator_of_notMem hX] using hnonneg X

/-- M7800 cutoff inequality, using the same-time expectation and Green marginal
providers (KM-PROVE-MAIN-CUTOFF-INEQUALITY). -/
theorem generic_speed_cutoff_inequality_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (t x lam : ℝ), x < 0 → ∀ eps : ℚ, 0 < eps →
          ∀ r : GenericRatioTime γ t t 0,
            Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure ∧
            genericPointRatio γ t x t 0 r (-(lam + (eps : ℝ)) * r.1) *
                (genericWholeLaw t (Q t 0)).toMeasure.real
                  (genericLowerSpeedCutoff lam (eps : ℝ) r.1) ≤
              (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) ∧
            (∫ X, genericRatioMartingale γ t x t 0 r X ∂(Q t 0).toMeasure) =
              Real.exp (genericCocycle γ t 0 t x) := by
  exact generic_speed_cutoff_inequality_provider_of_deps M P hP ν hν
    generic_ratio_expectation_same_time_provider stationary_extension_green_marginal
end KPZErgodicity

end
