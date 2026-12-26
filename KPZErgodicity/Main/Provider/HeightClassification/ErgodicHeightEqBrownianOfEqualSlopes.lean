module

public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.HeightClassification.HasHeightSlopes
public import KPZErgodicity.Frozen.Main.HeightClassification.IsErgodicHeightInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.IsInvariantHeightInitial
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Main.Provider.HeightClassification.ErgodicHeightClassification

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

universe u

set_option linter.unusedVariables false in
/-- In `cor:KPZerg` (`cor:KPZPerg.i`), an ergodic stationary height law with equal
left and right slopes is the Brownian height law with that drift. This proof assumes
`ergodic_height_classification_provider` from `KM-PROVE-MAIN-HEIGHT-CLASS`
(`thm:KPZunique`, parts `P.KPZ.iia` and `P.KPZ.iib`). It fills the omitted
comparison by uniqueness of the two limits on a common representative, identifying
both classification slopes with `lam`. -/
theorem ergodic_height_eq_brownian_of_equal_slopes_provider_of_deps
    (h_ergodic_height_classification_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
      (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
      (ν : Measure HeightState) [IsProbabilityMeasure ν]
      (hν : is_ergodic_height_initial M ν),
      ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ h ∂ν, has_height_slopes h am ap) ∧
        ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
          am = ap ∧ ν = brownianHeightLaw Q am))
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : is_invariant_height_initial M ν) (hν : is_ergodic_height_initial M ν)
    (lam : ℝ) (hslopes : ∀ᵐ h ∂ν, has_height_slopes h lam lam) :
    ν = brownianHeightLaw Q lam := by
  -- Apply P.KPZ.iia under ν and choose a height state where both slope assertions hold.
  obtain ⟨am, ap, _, hlimits, hidentify⟩ := h_ergodic_height_classification_provider M Q hQ ν hν
  obtain ⟨h, hclass, hequal⟩ := (hlimits.and hslopes).exists
  -- The representative already vanishes at zero, so normalization fixes it.
  have hnormalize : normalizeHeight h.1 = h := by
    have hnormalizeExp : AppendixCExtension.normalize (expHeightState h).1 = expHeightState h := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      simp only [AppendixCExtension.normalize, (expHeightState h).2, div_one]
    change logDensityState (AppendixCExtension.normalize (expHeightState h).1) = h
    rw [hnormalizeExp, exp_log_homeomorphisms_provider.2.2.2.2.1 h]
  -- Compare the limits of the same representative at each end.
  obtain ⟨hleft, hright⟩ := hclass h.1 hnormalize
  obtain ⟨hleftEqual, hrightEqual⟩ := hequal h.1 hnormalize
  rw [← atBot_Iio_eq] at hleft hleftEqual
  rw [← atTop_Ioi_eq] at hright hrightEqual
  have ham : am = lam := tendsto_nhds_unique hleft hleftEqual
  have hap : ap = lam := tendsto_nhds_unique hright hrightEqual
  -- Apply P.KPZ.iib, using its explicit zero-slope alternative when lam = 0.
  have halt : am ≠ -ap ∨ am = 0 ∧ ap = 0 := by
    rw [ham, hap]
    by_cases hlam : lam = 0
    · exact Or.inr ⟨hlam, hlam⟩
    · exact Or.inl fun heq => hlam (CharZero.neg_eq_self_iff.mp heq.symm)
  simpa only [ham] using (hidentify halt).2

/-- An ergodic stationary height law with equal slopes is Brownian, as in `cor:KPZerg`. -/
theorem ergodic_height_eq_brownian_of_equal_slopes_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hstat : is_invariant_height_initial M ν) (hν : is_ergodic_height_initial M ν)
    (lam : ℝ) (hslopes : ∀ᵐ h ∂ν, has_height_slopes h lam lam) :
    ν = brownianHeightLaw Q lam := by
  exact ergodic_height_eq_brownian_of_equal_slopes_provider_of_deps
    ergodic_height_classification_provider M Q hQ ν hstat hν lam hslopes

end KPZErgodicity

end
