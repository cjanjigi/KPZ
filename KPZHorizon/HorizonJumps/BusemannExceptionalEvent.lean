module

public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesProperties

@[expose] public section

open MeasureTheory Filter KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- H `itm:SHEBusedichot` in almost-sure form follows from JRS `th:La`,
`exceptional_slopes_properties_provider`. -/
theorem busemann_exceptional_empty_or_countable_dense_ae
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
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, exceptionalSlopes (B ω) = ∅) ∨
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        (exceptionalSlopes (B ω)).Countable ∧ Dense (exceptionalSlopes (B ω))) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let : μ.IsComplete := Measure.completion.isComplete P.1
  have hm (p q : ℚ) (h : (p : ℝ) < q) : MeasurableSet (exceptionalIntervalHitEvent B p q) :=
    (exceptional_interval_rational_jump_test_provider ι P W hW hrecall Z hZ B hB).2 p q h
  -- Rational intervals characterize emptiness and density.
  let H (p q : ℚ) : Set HermiteSobolev.HDual :=
    if (p : ℝ) < q then exceptionalIntervalHitEvent B p q else ∅
  have hH (p q : ℚ) : MeasurableSet (H p q) := by
    dsimp [H]
    split_ifs with h
    · exact hm p q h
    · exact MeasurableSet.empty
  have hempty : exceptionalEmptyEvent B = (⋃ p : ℚ, ⋃ q : ℚ, H p q)ᶜ := by
    ext ω
    simp only [exceptionalEmptyEvent, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro he ⟨p, q, hpq⟩
      dsimp [H] at hpq
      split_ifs at hpq
      · change (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω)).Nonempty at hpq
        simp [he] at hpq
      · exact hpq
    · intro hn
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨p, _, hp⟩ := exists_rat_btwn (show x - 1 < x by linarith)
      obtain ⟨q, hq, _⟩ := exists_rat_btwn (show x < x + 1 by linarith)
      apply hn
      refine ⟨p, q, ?_⟩
      have hpq : (p : ℝ) < q := lt_trans hp hq
      simp only [H, hpq, ↓reduceIte, exceptionalIntervalHitEvent, Set.mem_ofPred_eq]
      exact ⟨x, ⟨⟨hp.le, hq.le⟩, hx⟩⟩
  have hdense : MeasurableSet {ω | Dense (exceptionalSlopes (B ω))} := by
    have heq : {ω | Dense (exceptionalSlopes (B ω))} =
        ⋂ p : ℚ, ⋂ q : ℚ, if (p : ℝ) < q then H p q else Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hd p q
        by_cases hpq : (p : ℝ) < q
        · simp only [hpq, ↓reduceIte, H]
          obtain ⟨x, hx, hpx, hxq⟩ := hd.exists_between hpq
          exact ⟨x, ⟨⟨hpx.le, hxq.le⟩, hx⟩⟩
        · simp [hpq]
      · intro hh
        apply dense_of_exists_between
        intro a b hab
        obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
        obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
        have hh' := hh p q
        simp only [hpq, ↓reduceIte, H, exceptionalIntervalHitEvent, Set.mem_ofPred_eq] at hh'
        obtain ⟨x, hx, hxs⟩ := hh'
        exact ⟨x, hxs, lt_of_lt_of_le hap hx.1, lt_of_le_of_lt hx.2 hqb⟩
    rw [heq]
    apply MeasurableSet.iInter
    intro p
    apply MeasurableSet.iInter
    intro q
    split_ifs
    · exact hH p q
    · exact MeasurableSet.univ
  -- Completeness makes countability measurable modulo the common full event.
  obtain ⟨C, hCm, hC, hc⟩ := exceptional_slopes_countable_event ι P W hW hrecall Z hZ B hB
  have hCn : μ Cᶜ = 0 := (prob_compl_eq_zero_iff hCm).2 hC
  have hcount : MeasurableSet {ω | (exceptionalSlopes (B ω)).Countable} := by
    have hcompl : {ω | ¬ (exceptionalSlopes (B ω)).Countable} ⊆ Cᶜ := by
      intro ω hω hωC
      exact hω (hc ω hωC)
    have hn : μ {ω | ¬ (exceptionalSlopes (B ω)).Countable} = 0 :=
      measure_mono_null hcompl hCn
    have hh := (measurableSet_of_null hn).compl
    simpa only [Set.compl_ofPred, not_not] using hh
  -- Apply the mass dichotomy to these measurable branches.
  rcases (exceptional_slopes_properties_provider ι U R P W hW hrecall Z hZ B hB).2.2 with he | hd
  · left
    have hme : MeasurableSet (exceptionalEmptyEvent B) := by
      rw [hempty]
      exact (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => hH p q).compl
    have ha : ∀ᵐ ω ∂μ, ω ∈ exceptionalEmptyEvent B :=
      (ae_mem_iff_measure_eq hme.nullMeasurableSet).2 (by simpa [μ] using he)
    exact ha
  · right
    have hme : MeasurableSet (exceptionalCountableDenseEvent B) := hcount.inter hdense
    have ha : ∀ᵐ ω ∂μ, ω ∈ exceptionalCountableDenseEvent B :=
      (ae_mem_iff_measure_eq hme.nullMeasurableSet).2 (by simpa [μ] using hd)
    exact ha

end KPZHorizon
