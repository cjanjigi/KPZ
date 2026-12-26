module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelopeRational
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelopeFiniteOfSlope
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.IsDeviationEnvelopeValue

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The measurable envelope in `eq:Mdef` is the real value of the countable supremum
of the nonnegative rational deviations. -/
theorem deviationEnvelope_measurable_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ → Ω → ℝ) (θ ε : ℝ) (hε : 0 < ε) (hJ : ∀ x, Measurable (J x))
    (hContinuous : ∀ᵐ ω ∂P, Continuous (fun x => J x ω))
    (hSlope : ∀ᵐ ω ∂P, hasTwoEndSlopes (2 * θ) (fun x => J x ω)) :
    ∃ M : Ω → ℝ, Measurable M ∧
      ∀ᵐ ω ∂P, IsDeviationEnvelopeValue θ ε (fun x => J x ω) (M ω) := by
  -- Restrict the deviations to the countable rational set.
  let d : ℚ → Ω → ℝ := fun q ω => |J q ω - J 0 ω - 2 * θ * q| - ε * |(q : ℝ)|
  refine ⟨fun ω => (⨆ q, ENNReal.ofReal (d q ω)).toReal, ?_, ?_⟩
  -- Each rational deviation is measurable, as is their extended supremum.
  · exact ENNReal.measurable_toReal.comp (Measurable.iSup fun q =>
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (((hJ q).sub (hJ 0)).sub_const _)).sub_const _))
  · filter_upwards [hContinuous, hSlope] with ω hc hs
    -- The slope bounds give finiteness, and continuity gives the rational formula.
    have hf := deviationEnvelope_finite_of_slope (fun x => J x ω) θ ε hε hc hs
    let f : deviationFiniteLocus θ ε := ⟨fun x => J x ω, hf⟩
    have hr := deviationEnvelope_rational θ ε f hc
    have hb : BddAbove (range (fun q => d q ω)) := by
      rcases hf with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact hb ⟨q, rfl⟩
    have hn : 0 ≤ sSup (range (fun q => d q ω)) := by
      have h := le_csSup hb (mem_range_self (0 : ℚ))
      simpa [d] using h
    -- Compare the two suprema; the zero deviation makes the real supremum nonnegative.
    have he : (⨆ q, ENNReal.ofReal (d q ω)) =
        ENNReal.ofReal (sSup (range (fun q => d q ω))) := by
      apply le_antisymm
      · apply iSup_le
        intro q
        exact ENNReal.ofReal_le_ofReal (le_csSup hb (mem_range_self q))
      · have ht : (⨆ q, ENNReal.ofReal (d q ω)) ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun q =>
            ENNReal.ofReal_le_ofReal (le_csSup hb (mem_range_self q)))
        apply (ENNReal.ofReal_le_iff_le_toReal ht).2
        apply csSup_le (range_nonempty _)
        rintro _ ⟨q, rfl⟩
        exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun q => ENNReal.ofReal_le_ofReal (le_csSup hb (mem_range_self q))))).mp
            (le_iSup (fun q => ENNReal.ofReal (d q ω)) q)
    refine ⟨hf, ?_⟩
    rw [he, ENNReal.toReal_ofReal hn, hr]

end PathLaws.KS
end
