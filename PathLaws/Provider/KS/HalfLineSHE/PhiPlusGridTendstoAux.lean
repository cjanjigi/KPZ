module

public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.PositiveBoundaryTouch
import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvivalEvents

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set
open scoped ENNReal Topology

/-- The dyadic survival events decrease with mesh refinement, S, `eq:limphi`. -/
theorem dyadic_events_antitone (t : Ioi (0 : ℝ)) :
    Antitone (fun n : ℕ => positiveGridSurvival (dyadicMesh n) t) := by
  -- Double the integer index to represent the same time on the next mesh.
  apply antitone_nat_of_succ_le
  intro n Y hY s hs
  apply hY s
  obtain ⟨k, hk⟩ := hs
  refine ⟨2 * k, ?_⟩
  rw [hk]
  simp only [dyadicMesh, Subtype.coe_mk, pow_succ, Int.cast_mul, Int.cast_ofNat]
  field_simp

private theorem nonnegative_of_mem_iInter_positiveGridSurvival
    (t : Ioi (0 : ℝ)) (Y : GreensCDRP.Path 0 t)
    (hY : Y ∈ ⋂ n : ℕ, positiveGridSurvival (dyadicMesh n) t) (s : Icc (0 : ℝ) t) :
    0 ≤ Y s := by
  -- Round down so every approximant, including at the terminal time, lies in the interval.
  let k (n : ℕ) : ℤ := ⌊(s : ℝ) * (2 : ℝ) ^ n⌋
  let r (n : ℕ) : ℝ := (k n : ℝ) * (dyadicMesh n : ℝ)
  have hr_le (n : ℕ) : r n ≤ s := by
    change (k n : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ s
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
    exact Int.floor_le _
  have hr_lower (n : ℕ) : (s : ℝ) - dyadicMesh n ≤ r n := by
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hstep : (s : ℝ) < ((k n : ℝ) + 1) / (2 : ℝ) ^ n :=
      (lt_div_iff₀ hpow).2 (Int.lt_floor_add_one _)
    rw [add_div, div_eq_mul_inv (k n : ℝ), one_div] at hstep
    exact (sub_lt_iff_lt_add.mpr hstep).le
  have hr_nonneg (n : ℕ) : 0 ≤ r n := by
    have hk : 0 ≤ k n := Int.floor_nonneg.mpr (mul_nonneg s.2.1 (by positivity))
    exact mul_nonneg (Int.cast_nonneg_iff.mpr hk) (dyadicMesh n).2.le
  let u (n : ℕ) : Icc (0 : ℝ) t :=
    ⟨r n, hr_nonneg n, (hr_le n).trans s.2.2⟩
  -- The rounding error is at most one mesh width, which tends to zero.
  have hmesh : Tendsto (fun n => (dyadicMesh n : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hu : Tendsto u atTop (𝓝 s) := by
    apply tendsto_subtype_rng.mpr
    have hlower : Tendsto (fun n => (s : ℝ) - dyadicMesh n) atTop (𝓝 (s : ℝ)) := by
      have hs : Tendsto (fun _ : ℕ => (s : ℝ)) atTop (𝓝 (s : ℝ)) := tendsto_const_nhds
      simpa only [sub_zero] using hs.sub hmesh
    exact hlower.squeeze tendsto_const_nhds hr_lower hr_le
  have hpos (n : ℕ) : 0 < Y (u n) := (mem_iInter.mp hY n) (u n) ⟨k n, rfl⟩
  -- Continuity transfers grid positivity to weak positivity at the chosen time.
  have hval : Tendsto (fun n => Y (u n)) atTop (𝓝 (Y s)) :=
    (Y.continuous.tendsto s).comp hu
  exact ge_of_tendsto' hval fun n => (hpos n).le

/-- The grid survival masses converge to the strict survival mass in
Dunlap–Sørensen, `eq:limphi`, under the boundary-touch nullity of KS-E42. -/
theorem positiveGridSurvival_measure_tendsto (t : Ioi (0 : ℝ)) (Q : PathLaw 0 t)
    (hnull : Q.toMeasure (positiveBoundaryTouch t) = 0) :
    Tendsto (fun n => Q.toMeasure.real (positiveGridSurvival (dyadicMesh n) t)) atTop
      (𝓝 (Q.toMeasure.real (positiveSurvival t))) := by
  let A (n : ℕ) := positiveGridSurvival (dyadicMesh n) t
  -- Away from the null event, weak positivity on the interval is strict.
  have havoid : ∀ᵐ Y ∂Q.toMeasure, Y ∉ positiveBoundaryTouch t := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hsame : (⋂ n, A n) =ᵐ[Q.toMeasure] positiveSurvival t := by
    filter_upwards [havoid] with Y hY
    apply propext
    constructor
    · intro hgrid
      have hweak := nonnegative_of_mem_iInter_positiveGridSurvival t Y hgrid
      exact fun s => lt_of_le_of_ne (hweak s) (fun hs => hY ⟨hweak, s, hs.symm⟩)
    · intro hstrict
      exact mem_iInter.mpr fun _ s _ => hstrict s
  -- Continuity from above applies to the measurable, decreasing grid events.
  have hmeas (n : ℕ) : MeasurableSet (A n) :=
    (positiveGridSurvival_events (dyadicMesh n) t t.2).1
  have hlimit : Tendsto (fun n => Q.toMeasure (A n)) atTop
      (𝓝 (Q.toMeasure (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet)
      (dyadic_events_antitone t) ⟨0, measure_ne_top _ _⟩
  rw [measure_congr hsame] at hlimit
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlimit

end PathLaws.KS

end
