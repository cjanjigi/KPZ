module

public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPointRatio
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerDensity
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace KPZErgodicity
open MeasureTheory Filter
open scoped ENNReal Topology

/-- The cancellation step in the omitted calculation deriving Q132: multiply the
one-time marginal density by the point ratio and cancel its positive Green factor,
leaving the integrand evaluated by recovery formula NEBus-tmp. -/
theorem generic_density_mul_point_ratio (γ : AppendixCExtension.Gamma)
    (s x t y : ℝ) (r : GenericRatioTime γ t s x) (z : ℝ) :
    genericPolymerDensity γ r.1 s r.2.2.1 z x *
        genericPointRatio γ t y s x r z =
      genericRecoveryIntegrand γ s x r.1 t y r.2.1 z := by
  unfold genericPolymerDensity genericPointRatio genericRecoveryIntegrand
  have hne : genericGreen γ r.1 z s x r.2.2.1 ≠ 0 :=
    ne_of_gt (r.2.2.2 r.2.2.1 z)
  field_simp

private theorem generic_one_time_mesh (γ : AppendixCExtension.Gamma) (s x : ℝ) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (r : ℝ) (hrs : r < s) :
    (Q s x).toMeasure.map (fun X => fun _ : Fin 1 => X ⟨r, hrs.le⟩) =
      volume.withDensity (fun u : Fin 1 → ℝ => ENNReal.ofReal
        (genericPolymerDensity γ r s hrs (u 0) x)) := by
  -- Append the endpoint to the single earlier time and use the mesh law.
  let τ : Fin 2 → Set.Iic s := Fin.snoc (fun _ : Fin 1 => ⟨r, hrs.le⟩) ⟨s, show s ≤ s from le_rfl⟩
  have hτ0 : τ 0 = ⟨r, hrs.le⟩ := Fin.snoc_apply_zero _ _
  have hlast : Fin.last 1 = (1 : Fin 2) := by decide
  have hτ1 : τ 1 = ⟨s, show s ≤ s from le_rfl⟩ := by
    rw [← hlast]; exact Fin.snoc_last _ _
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    exact hrs
  -- The one-factor mesh density is the one-time density.
  have hm := (hQ s x).2 1 τ hτ (by rw [hlast, hτ1])
  convert hm using 1
  · congr 1
    funext X i
    fin_cases i
    rfl
  · congr 2
    funext u
    have hu1 : Fin.snoc (α := fun _ => ℝ) u x 1 = x := by
      rw [← hlast]; exact Fin.snoc_last _ _
    simp [genericPolymerMeshDensity, hτ0, hτ1, hu1]
private theorem generic_ratio_integral_recovery (γ : AppendixCExtension.Gamma) (s x t y : ℝ)
    (r : GenericRatioTime γ t s x)
    (hr : Integrable (genericRecoveryIntegrand γ s x r.1 t y r.2.1) volume)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q) :
    Integrable (genericRatioMartingale γ t y s x r) (Q s x).toMeasure ∧
    (∫ X, genericRatioMartingale γ t y s x r X ∂(Q s x).toMeasure) =
      ∫ z, genericRecoveryIntegrand γ s x r.1 t y r.2.1 z := by
  let D := fun z => genericPolymerDensity γ r.1 s r.2.2.1 z x
  let R := fun z => genericPointRatio γ t y s x r z
  let ev : (Fin 1 → ℝ) → ℝ := fun u => u 0
  let e : BackwardPolymerPath s → (Fin 1 → ℝ) := fun X _ => X ⟨r.1, r.2.2.1.le⟩
  -- Continuity supplies the measurability needed for both measure transfers.
  have hgreen (a b : ℝ) (hab : r.1 < a) :
      Continuous (fun z => genericGreen γ r.1 z a b hab) := by
    unfold genericGreen
    apply γ.1.continuous.comp
    fun_prop
  have hcoc : Continuous (fun z => genericCocycle γ s x r.1 z) := by
    unfold genericCocycle
    fun_prop
  have hD : Continuous D := by
    dsimp [D, genericPolymerDensity, genericRecoveryIntegrand]
    exact (hgreen s x r.2.2.1).mul (Real.continuous_exp.comp hcoc)
  have hR : Continuous R := by
    dsimp [R, genericPointRatio]
    exact (hgreen t y r.2.1).div (hgreen s x r.2.2.1)
      (fun z => ne_of_gt (r.2.2.2 r.2.2.1 z))
  have hnn : ∀ z, 0 ≤ D z := by
    intro z
    exact mul_nonneg (le_of_lt (r.2.2.2 r.2.2.1 z)) (le_of_lt (Real.exp_pos _))
  have he : Measurable e := Measurable.of_eval (fun _ => ContinuousMap.measurable_eval _)
  have hm : Measure.map e (Q s x).toMeasure =
      volume.withDensity (fun u => ENNReal.ofReal (D (ev u))) := generic_one_time_mesh γ s x Q hQ r.1 r.2.2.1
  -- Identify Lebesgue measure on the one-coordinate mesh with Lebesgue measure on ℝ.
  have hp := volume_preserving_funUnique (Fin 1) ℝ
  have hint : Integrable (fun u => D (ev u) * R (ev u)) volume := by
    have heq : (fun u => D (ev u) * R (ev u)) =
        (genericRecoveryIntegrand γ s x r.1 t y r.2.1 ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) := by
      funext u
      exact generic_density_mul_point_ratio γ s x t y r (u 0)
    rw [heq]
    exact hp.integrable_comp_of_integrable hr
  have hmeas : Measurable (fun u => ENNReal.ofReal (D (ev u))) :=
    (hD.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  have htop : ∀ᵐ u ∂(volume : Measure (Fin 1 → ℝ)), ENNReal.ofReal (D (ev u)) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  -- Cancel the density against the ratio before transferring integrability to paths.
  have hI : Integrable (fun u => R (ev u)) (Measure.map e (Q s x).toMeasure) := by
    rw [hm, integrable_withDensity_iff_integrable_smul' hmeas htop]
    simpa [ENNReal.toReal_ofReal, hnn, smul_eq_mul] using hint
  have hRm : AEStronglyMeasurable (fun u => R (ev u)) (Measure.map e (Q s x).toMeasure) :=
    (hR.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
  constructor
  · exact (integrable_map_measure hRm he.aemeasurable).mp hI
  -- The same change of measure and cancellation gives the integral identity.
  · change (∫ X, R (ev (e X)) ∂(Q s x).toMeasure) = _
    rw [← integral_map he.aemeasurable hRm, hm,
      integral_withDensity_eq_integral_toReal_smul hmeas htop]
    simp only [ENNReal.toReal_ofReal, hnn, smul_eq_mul]
    change (∫ (u : Fin 1 → ℝ), genericPolymerDensity γ r.1 s r.2.2.1 (u 0) x * genericPointRatio γ t y s x r (u 0)) = _
    simp_rw [generic_density_mul_point_ratio]
    exact hp.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding _

set_option linter.unusedVariables false in
/-- The expected generic ratio is the corrected Q132 identity for the generic
Green–cocycle pair prescribed by KM-E14. Its recovery input is
`stationary_extension_properties_provider`, which supplies recovery formula
NEBus-tmp on the same event. -/
theorem generic_ratio_expectation_provider_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_stationary_extension_properties :
      (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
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
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (s x t y : ℝ) (r : GenericRatioTime γ t s x),
          Integrable (genericRatioMartingale γ t y s x r) (Q s x).toMeasure ∧
          (∫ X, genericRatioMartingale γ t y s x r X ∂(Q s x).toMeasure) =
            Real.exp (genericCocycle γ s x t y) := by
  -- Retain the extension's full-measure event and its recovery identity.
  obtain ⟨⟨E, hE, hνE, hprops⟩, _⟩ := h_stationary_extension_properties
  refine ⟨E, hE, hνE, ?_⟩
  intro γ hγ
  refine ⟨(hprops γ hγ).1, ?_⟩
  intro Q hQ s x t y r
  -- Integrate the one-time density, then use recovery at the same root.
  have hrec := (hprops γ hγ).2.2.1 s x r.1 t y r.2.1
  obtain ⟨hint, heq⟩ := generic_ratio_integral_recovery γ s x t y r hrec.1 Q hQ
  exact ⟨hint, heq.trans hrec.2.symm⟩

/-- `Q132`: the stationary extension properties give the expected generic ratio
on a single full-measure event. -/
theorem generic_ratio_expectation_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ (s x t y : ℝ) (r : GenericRatioTime γ t s x),
          Integrable (genericRatioMartingale γ t y s x r) (Q s x).toMeasure ∧
          (∫ X, genericRatioMartingale γ t y s x r X ∂(Q s x).toMeasure) =
            Real.exp (genericCocycle γ s x t y) := by
  exact generic_ratio_expectation_provider_of_deps M P hP ν hν
    (stationary_extension_properties_provider M P hP ν hν)

end KPZErgodicity

end
