module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarClassification

@[expose] public section

universe u

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

set_option linter.unusedVariables false in
/-- `cor:erg.i`, conditional on `ergodic_scalar_classification_provider`
from task `KM-PROVE-MAIN-SCALAR-CLASS`: equal slopes identify the Brownian law. -/
theorem ergodic_scalar_eq_brownian_of_equal_slopes_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (h_ergodic_scalar_classification_provider :
    ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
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
              am = ap ∧ ν = brownianClassLaw Q am))) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass → ∀ lam : ℝ,
        (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) → ν = brownianClassLaw Q lam := by
  -- Use the same evolution witness supplied by scalar classification.
  obtain ⟨S, hS, hSm, hclass⟩ := h_ergodic_scalar_classification_provider M Q hQ
  refine ⟨S, hS, hSm, ?_⟩
  intro ν hν herg hnon lam hslopes
  let : IsProbabilityMeasure ν := hν
  rcases hclass ν hν herg with hcem | ⟨_, am, ap, _, hlimits, hidentify⟩
  · exact (hnon hcem).elim
  -- Choose a class in the common full event and a representative of it.
  obtain ⟨q, hq, hq'⟩ := (hlimits.and hslopes).exists
  obtain ⟨f, hf⟩ := hq.1
  have hnorm : AppendixCExtension.normalize f.1 = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp only [AppendixCExtension.normalize, f.2, div_one]
  have hrep : continuousStateClass (AppendixCExtension.normalize f.1) = q := by
    rw [hnorm]
    exact hf
  have hl := hq.2 f.1 hrep
  have hl' := hq'.2 f.1 hrep
  -- Uniqueness of limits on both half-lines identifies the slopes.
  have hleft : NeBot (comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) := by
    apply Filter.NeBot.comap_of_range_mem
    · infer_instance
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hright : NeBot (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) := by
    apply Filter.NeBot.comap_of_range_mem
    · infer_instance
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have ham : am = lam := tendsto_nhds_unique hl.1 hl'.1
  have hap : ap = lam := tendsto_nhds_unique hl.2 hl'.2
  -- The classification alternative also covers the zero slope.
  have halt : am ≠ -ap ∨ am = 0 ∧ ap = 0 := by
    rw [ham, hap]
    by_cases h : lam = 0
    · exact Or.inr ⟨h, h⟩
    · left
      intro heq
      apply h
      linarith
  simpa only [ham] using (hidentify halt).2

/-- An ergodic scalar law with equal slopes is the corresponding Brownian law
(`cor:erg.i`). -/
theorem ergodic_scalar_eq_brownian_of_equal_slopes_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass → ∀ lam : ℝ,
        (∀ᵐ q ∂ν, has_class_log_slopes q lam lam) → ν = brownianClassLaw Q lam := by
  exact ergodic_scalar_eq_brownian_of_equal_slopes_provider_of_deps M Q hQ
    ergodic_scalar_classification_provider

end KPZErgodicity

end
