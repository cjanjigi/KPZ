module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw
public import GreensCDRP.Polymer.HolderMeasurable

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace KPZErgodicity

-- A finite seminorm bounds each difference quotient on the window.
private theorem window_holder (r t : ℝ) (α : ℝ≥0) (X : GreensCDRP.Path r t)
    (hX : GreensCDRP.pathHolderSeminorm (α : ℝ) X < ⊤) :
    HolderOnWith (GreensCDRP.pathHolderSeminorm (α : ℝ) X).toNNReal α X Set.univ := by
  intro u _ v _
  -- Distinct points give a positive denominator; equal points are immediate.
  by_cases huv : u = v
  · subst v
    simp
  · have hd : 0 < |u.1 - v.1| := abs_pos.mpr (sub_ne_zero.mpr
      (fun h => huv (Subtype.ext h)))
    have hp : 0 < |u.1 - v.1| ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
    have hsup : ENNReal.ofReal (|X u - X v| / |u.1 - v.1| ^ (α : ℝ)) ≤
        GreensCDRP.pathHolderSeminorm (α : ℝ) X :=
      le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))
    have hreal := ENNReal.toReal_mono hX.ne hsup
    rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hp.le)] at hreal
    have hbound : |X u - X v| ≤
        (GreensCDRP.pathHolderSeminorm (α : ℝ) X).toReal *
          |u.1 - v.1| ^ (α : ℝ) := (div_le_iff₀ hp).mp hreal
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, Real.dist_eq,
      Subtype.dist_eq, ENNReal.coe_toNNReal_eq_toReal] using hbound

-- Precomposition with the continuous inclusion of [r, t] into (−∞, t]
-- makes window restriction continuous, hence measurable.
private theorem measurable_window (r t : ℝ) :
    Measurable (backwardPolymerWindow r t) := by
  let i : C(Set.Icc r t, Set.Iic t) := ⟨fun s => ⟨s.1, s.2.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  change Measurable (fun X : BackwardPolymerPath t => X.comp i)
  exact ContinuousMap.continuous_precomp i |> Continuous.measurable

/-- Finite-window Hölder support transfers to locally Hölder backward paths
  (sem-pol.a). -/
theorem backwardPolymer_window_holder_support (t : ℝ) (α : ℝ≥0)
    (Q : BackwardPolymerLaw t)
    (_hα_pos : 0 < α) (_hα_lt : α < 1 / 2)
    (hQ : ∀ r < t, (backwardPolymerWindowLaw r t Q).toMeasure
      {X | GreensCDRP.pathHolderSeminorm (α : ℝ) X < ⊤} = 1) :
    ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X := by
  -- Pull each full event back along the measurable window restriction.
  have hae (n : ℕ) : ∀ᵐ X ∂Q.toMeasure,
      GreensCDRP.pathHolderSeminorm (α : ℝ)
        (backwardPolymerWindow (t - (n + 1)) t X) < ⊤ := by
    have hm : MeasurableSet {X : GreensCDRP.Path (t - (n + 1)) t |
        GreensCDRP.pathHolderSeminorm (α : ℝ) X < ⊤} :=
      measurableSet_lt (GreensCDRP.measurable_pathHolder _ _ _) measurable_const
    have hlt : t - (n + 1 : ℝ) < t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := (ae_iff_prob_eq_one ((GreensCDRP.measurable_pathHolder _ _ _).lt measurable_const)).mpr (hQ _ hlt)
    rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_window _ _).aemeasurable hm] at h
    exact h
  -- One event supports every window in the countable exhaustion.
  filter_upwards [ae_all_iff.mpr hae] with X hX
  intro r _
  obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
  have hnr : t - (n + 1 : ℝ) ≤ r := by linarith
  let C := (GreensCDRP.pathHolderSeminorm (α : ℝ)
    (backwardPolymerWindow (t - (n + 1)) t X)).toNNReal
  refine ⟨C, ?_⟩
  -- Restrict the Hölder bound to the chosen compact interval, including t.
  intro u hu v hv
  let u' : Set.Icc (t - (n + 1 : ℝ)) t := ⟨u.1, hnr.trans hu, u.2⟩
  let v' : Set.Icc (t - (n + 1 : ℝ)) t := ⟨v.1, hnr.trans hv, v.2⟩
  have hw := window_holder _ _ α (backwardPolymerWindow (t - (n + 1)) t X) (hX n)
  have hb := hw u' (Set.mem_univ _) v' (Set.mem_univ _)
  simpa only [backwardPolymerWindow, ContinuousMap.comp_apply, u', v',
    Subtype.edist_eq, ContinuousMap.coe_mk, C] using hb

end KPZErgodicity
