module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericTailIntegrand
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerTailHarmonic
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

/-- The tail null equivalence from `harmonic`, conditional on the frozen harmonicity
and stationary extension properties from tasks KM-PROVE-MAIN-GENERIC-HARMONIC and
KM-PROVE-MAIN-EXTENSION. -/
theorem generic_polymer_tail_null_iff_provider_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (_hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_harmonic : ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
          ∀ (s t y : ℝ) (hst : s < t),
            Integrable (genericTailIntegrand γ Q G s t hst y) volume ∧
            (genericWholeLaw t (Q t y)).toMeasure.real G =
              ∫ x, genericTailIntegrand γ Q G s t hst y x)
    (h_extension : (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      (∀ r x s y t z : ℝ,
        genericCocycle γ r x s y + genericCocycle γ s y t z =
          genericCocycle γ r x t z) ∧
      (∀ (s x r t y : ℝ) (hrt : r < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
        Real.exp (genericCocycle γ s x t y) =
          ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
      ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
    ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
          ∀ s x t y : ℝ,
            ((genericWholeLaw s (Q s x)).toMeasure G = 0 ↔
              (genericWholeLaw t (Q t y)).toMeasure G = 0) := by
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨A, hA, hA1, hAprop⟩ := h_harmonic
  obtain ⟨⟨B, hB, hB1, hBprop⟩, _⟩ := h_extension
  -- Work on the common full-measure event.
  refine ⟨A ∩ B, hA.inter hB, ?_, ?_⟩
  · rw [measure_inter_conull (by rw [measure_compl hB (measure_ne_top ν B), measure_univ, hB1, tsub_self]), hA1]
  · intro γ hγ Q hQ G hG s x t y
    have hp := (hBprop γ hγ.2).1
    have hh := hAprop γ hγ.1 Q hQ G hG
    let r := min s t - 1
    have hrs : r < s := by dsimp [r]; linarith [min_le_left s t]
    have hrt : r < t := by dsimp [r]; linarith [min_le_right s t]
    -- Strict positivity identifies each root's null event with the same a.e. condition.
    have hz (u v : ℝ) (hru : r < u) :
        (genericWholeLaw u (Q u v)).toMeasure G = 0 ↔
          ∀ᵐ z ∂volume, (genericWholeLaw r (Q r z)).toMeasure.real G = 0 := by
      have hi := hh r u v hru
      have hd (z : ℝ) : 0 < genericPolymerDensity γ r u hru z v := by
        exact mul_pos (hp r u hru z v) (Real.exp_pos _)
      have hn : 0 ≤ genericTailIntegrand γ Q G r u hru v := by
        intro z
        exact mul_nonneg (hd z).le (ENNReal.toReal_nonneg)
      rw [← measureReal_eq_zero_iff, hi.2, integral_eq_zero_iff_of_nonneg hn hi.1]
      constructor <;> intro h <;> filter_upwards [h] with z hz
      · exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hd z))
      · simp [genericTailIntegrand, hz]
    exact (hz s x hrs).trans (hz t y hrt).symm

/-- The null equivalence follows from `harmonic` (MAMS-Resubmission-26May12,
lines 5138–5141): apply the identity at a shared earlier time and use the
strictly positive polymer densities. -/
theorem generic_polymer_tail_null_iff_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
          ∀ s x t y : ℝ,
            ((genericWholeLaw s (Q s x)).toMeasure G = 0 ↔
              (genericWholeLaw t (Q t y)).toMeasure G = 0) := by
  exact generic_polymer_tail_null_iff_provider_of_deps M P hP ν hν
    (generic_polymer_tail_harmonic_provider M P hP ν hν)
    (stationary_extension_properties_provider M P hP ν hν)

end KPZErgodicity

end
