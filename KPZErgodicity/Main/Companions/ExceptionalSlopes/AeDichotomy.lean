module

public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- In `th:La:e`, either the exceptional set is almost surely empty or it is
almost surely countable and dense. This retains the two almost-sure conclusions
used in `exceptional_slopes_properties_provider` (ExceptionalSlopesProperties.lean:178,213). -/
theorem exceptional_slopes_ae_dichotomy
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalEmptyEvent B) ∨
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent B) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  by_cases havoid : ∃ p q : ℚ, (p : ℝ) < q ∧
      μ (exceptionalIntervalAvoidEvent B p q) = 1
  · left
    obtain ⟨p, q, hpq, hp⟩ := havoid
    -- Every rational translate of this one full avoidance event is full.
    have htrans (r : ℚ) : ∀ᵐ ω ∂μ,
        ω ∈ exceptionalIntervalAvoidEvent B ((p : ℝ) + r) ((q : ℝ) + r) := by
      have hm := (exceptional_interval_zero_one_provider ι P W hW hrecall Z hZ B hB
        ((p : ℝ) + r) ((q : ℝ) + r) (by linarith)).1
      have he := exceptional_interval_avoid_translate ι U R P W hW hrecall Z hZ B hB p q r hpq
      apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).2
      simpa [μ, ← he] using hp
    -- Intersect the avoidance events before testing arbitrary real slopes.
    have hall := ae_all_iff.mpr htrans
    filter_upwards [hall] with ω hω
    change exceptionalSlopes (B ω) = ∅
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    -- A rational shift places x inside the translated interval.
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x - (q : ℝ) < x - (p : ℝ) by linarith)
    have hav := hω r
    change Set.Icc ((p : ℝ) + r) ((q : ℝ) + r) ∩ exceptionalSlopes (B ω) = ∅ at hav
    have : x ∈ Set.Icc ((p : ℝ) + r) ((q : ℝ) + r) ∩ exceptionalSlopes (B ω) :=
      ⟨⟨by linarith, by linarith⟩, hx⟩
    rw [hav] at this
    exact this
  · right
    -- Use the provider's common countability event for all slopes.
    obtain ⟨C, hCm, hC, hc⟩ := exceptional_slopes_countable_event ι P W hW hrecall Z hZ B hB
    have hcae : ∀ᵐ ω ∂μ, ω ∈ C :=
      (ae_mem_iff_measure_eq hCm.nullMeasurableSet).2 (by simpa [μ] using hC)
    -- Zero-one and the failure of the first branch force every rational interval to be hit.
    have hhit (p q : ℚ) : ∀ᵐ ω ∂μ, (p : ℝ) < q →
        (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω)).Nonempty := by
      by_cases hpq : (p : ℝ) < q
      · have hz := exceptional_interval_zero_one_provider ι P W hW hrecall Z hZ B hB p q hpq
        have hzero : μ (exceptionalIntervalAvoidEvent B p q) = 0 := by
          have h01 : μ (exceptionalIntervalAvoidEvent B p q) = 0 ∨
              μ (exceptionalIntervalAvoidEvent B p q) = 1 := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz.2
          exact h01.resolve_right (fun h => havoid ⟨p, q, hpq, h⟩)
        have hae : ∀ᵐ ω ∂μ, ω ∉ exceptionalIntervalAvoidEvent B p q := ae_iff.mpr (by simpa using hzero)
        filter_upwards [hae] with ω hω _
        change ¬ (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω) = ∅) at hω
        exact Set.nonempty_iff_ne_empty.mpr hω
      · exact Filter.Eventually.of_forall (fun _ h => (hpq h).elim)
    -- The rational intervals form a countable family, so all hits hold simultaneously.
    have hall : ∀ᵐ ω ∂μ, ∀ p q : ℚ, (p : ℝ) < q →
        (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω)).Nonempty :=
      ae_all_iff.mpr (fun p => ae_all_iff.mpr (hhit p))
    filter_upwards [hcae, hall] with ω hω hh
    change (exceptionalSlopes (B ω)).Countable ∧ Dense (exceptionalSlopes (B ω))
    refine ⟨hc ω hω, dense_of_exists_between ?_⟩
    intro a b hab
    -- Two rational endpoints fit strictly inside any nonempty open interval.
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    obtain ⟨x, hx, hxs⟩ := hh p q hpq
    exact ⟨x, hxs, lt_of_lt_of_le hap hx.1, lt_of_le_of_lt hx.2 hqb⟩

end KPZErgodicity
end
