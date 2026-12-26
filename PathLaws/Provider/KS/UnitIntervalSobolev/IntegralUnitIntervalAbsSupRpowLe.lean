module

public import PathLaws.Frozen.KS.UnitIntervalSobolev.UnitIntervalAbsSupRpowLe

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- The expected unit-interval maximum estimate in Dunlap–Sørensen `eq:Sgoesaway`. -/
theorem integral_unitInterval_absSup_rpow_le_provider (p : ℝ) (hp : 1 < p) :
    ∃ Cₚ : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : Ω → ℝ → ℝ),
      (∀ᵐ ω ∂P, ContDiffOn ℝ 1 (f ω) unitInterval) →
      Measurable (fun z : Ω × unitInterval => f z.1 z.2) →
      Measurable (fun z : Ω × unitInterval => derivWithin (f z.1) unitInterval z.2) →
      Integrable (fun z : Ω × ℝ => |f z.1 z.2| ^ p)
        (P.prod (volume.restrict unitInterval)) →
      Integrable (fun z : Ω × ℝ => |derivWithin (f z.1) unitInterval z.2| ^ p)
        (P.prod (volume.restrict unitInterval)) →
      (∀ᵐ ω ∂P, unitIntervalAbsSup (f ω) ≠ ⊤) ∧
      (∀ᵐ y ∂(volume.restrict unitInterval),
        Integrable (fun ω => |f ω y| ^ p) P ∧
        Integrable (fun ω => |derivWithin (f ω) unitInterval y| ^ p) P) ∧
      IntegrableOn (fun y => ∫ ω, |f ω y| ^ p ∂P) unitInterval ∧
      IntegrableOn (fun y => ∫ ω, |derivWithin (f ω) unitInterval y| ^ p ∂P) unitInterval ∧
      Integrable (fun ω => (unitIntervalAbsSup (f ω)).toReal ^ p) P ∧
      (∫ ω, (unitIntervalAbsSup (f ω)).toReal ^ p ∂P) ≤ Cₚ *
        ((∫ y in unitInterval, ∫ ω, |f ω y| ^ p ∂P) +
          (∫ y in unitInterval, ∫ ω, |derivWithin (f ω) unitInterval y| ^ p ∂P)) := by
  classical
  refine ⟨(2 : ℝ) ^ (p - 1), ?_⟩
  intro Ω _ P _ f hcont hmeas _ hf hd
  let A : Ω → ℝ := fun ω => ∫ y in unitInterval, |f ω y| ^ p
  let B : Ω → ℝ := fun ω => ∫ y in unitInterval, |derivWithin (f ω) unitInterval y| ^ p
  have hA : Integrable A P := hf.integral_prod_left
  have hB : Integrable B P := hd.integral_prod_left
  -- Apply the deterministic Morrey bound to almost every path.
  have hpath : ∀ᵐ ω ∂P, unitIntervalAbsSup (f ω) ≠ ⊤ ∧
      (unitIntervalAbsSup (f ω)).toReal ^ p ≤ (2 : ℝ) ^ (p - 1) * (A ω + B ω) := by
    filter_upwards [hcont] with ω hω
    obtain ⟨hfin, _, _, hbound⟩ := unitInterval_absSup_rpow_le p hp (f ω) hω
    exact ⟨hfin, hbound⟩
  -- Restrict to a measurable full-measure set of continuous paths to measure the supremum.
  obtain ⟨s, hs, hsm, hsub⟩ := hcont.exists_measurable_mem
  have hsupmeas : Measurable (fun ω => ⨆ y : unitInterval,
      if ω ∈ s then ENNReal.ofReal |f ω y| else 0) := by
    rw [show (fun ω => ⨆ y : unitInterval, if ω ∈ s then ENNReal.ofReal |f ω y| else 0) =
      (⨆ y : unitInterval, fun ω => if ω ∈ s then ENNReal.ofReal |f ω y| else 0) by
        ext ω; simp only [iSup_apply]]
    apply measurable_iSup_of_lowerSemicontinuous
    · intro y
      exact (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (hmeas.comp (measurable_id.prodMk measurable_const)))).ite hsm measurable_const
    · intro ω
      by_cases hω : ω ∈ s
      · simp only [hω, ite_true]
        apply Continuous.lowerSemicontinuous
        exact ENNReal.continuous_ofReal.comp
          (((hsub ω hω).continuousOn.comp_continuous continuous_subtype_val
            (fun y => y.property)).abs)
      · simp only [hω, ite_false]
        exact continuous_const.lowerSemicontinuous
  have hsupae : AEMeasurable (fun ω => unitIntervalAbsSup (f ω)) P := by
    apply hsupmeas.aemeasurable.congr
    filter_upwards [hs] with ω hω
    simp [unitIntervalAbsSup, hω]
  have hpowmeas : AEStronglyMeasurable
      (fun ω => (unitIntervalAbsSup (f ω)).toReal ^ p) P := by
    exact (hsupae.ennreal_toReal.pow_const p).aestronglyMeasurable
  -- The product moments supply an integrable majorant for the maximum.
  have hmaj : Integrable (fun ω => (2 : ℝ) ^ (p - 1) * (A ω + B ω)) P :=
    (hA.add hB).const_mul _
  have hpow : Integrable (fun ω => (unitIntervalAbsSup (f ω)).toReal ^ p) P := by
    apply hmaj.mono' hpowmeas
    filter_upwards [hpath] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] using hω.2
  refine ⟨hpath.mono fun _ h => h.1, hf.prod_left_ae.and hd.prod_left_ae,
    hf.integral_prod_right, hd.integral_prod_right, hpow, ?_⟩
  -- Integrate the pathwise bound and interchange the two integrals by Fubini.
  calc
    (∫ ω, (unitIntervalAbsSup (f ω)).toReal ^ p ∂P) ≤
        ∫ ω, (2 : ℝ) ^ (p - 1) * (A ω + B ω) ∂P :=
      integral_mono_ae hpow hmaj (hpath.mono fun _ h => h.2)
    _ = (2 : ℝ) ^ (p - 1) * ((∫ ω, A ω ∂P) + ∫ ω, B ω ∂P) := by
      rw [integral_const_mul, integral_add hA hB]
    _ = _ := by simp only [A, B, integral_integral_swap (f := fun ω y => |f ω y| ^ p) hf,
        integral_integral_swap (f := fun ω y => |derivWithin (f ω) unitInterval y| ^ p) hd]

end PathLaws

end
