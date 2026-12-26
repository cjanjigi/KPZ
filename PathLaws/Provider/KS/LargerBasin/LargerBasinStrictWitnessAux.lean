module

public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatumMemInitialDataClassIff
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace PathLaws.KS

open Filter KPZErgodicity KPZErgodicity.AppendixC Set
open scoped Topology

private theorem stationary_height_mem_iff (f : HeightProfile) (lam : ℝ) :
    heightStationaryDatum f ∈ initialDataClass lam ↔
      let g : ℝ → PositiveReal := fun x => ⟨Real.exp (f.1 x), Real.exp_pos _⟩
      (0 < lam → g1 g lam) ∧ (lam < 0 → g2 g lam) ∧ (lam = 0 → g3 g) := by
  let g : ℝ → PositiveReal := fun x => ⟨Real.exp (f.1 x), Real.exp_pos _⟩
  -- The positive density is Borel and its logarithm is the continuous height.
  have hg : Measurable g := (Real.continuous_exp.comp f.2.1).measurable.subtype_mk
  have hlocal : locally_bounded_log g := by
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image f.2.1.abs).bddAbove
    exact ⟨M, fun x hx => (Real.log_exp (f.1 x)).symm ▸ hM (mem_image_of_mem _ hx)⟩
  exact stationary_datum_mem_initial_data_class_iff lam g hg hlocal

/-- The two one-sided heights in the strict witness for S, Remark 2.12, meet the
signed JRS `specialW` conditions by `stationary_datum_mem_initial_data_class_iff`. -/
theorem one_sided_pair_mem_basin (θ : Ioi (0 : ℝ)) (p : HeightProfile × HeightProfile)
    (hleft : ∀ x : ℝ, p.1.1 x = θ.1 * max (-x) 0)
    (hright : ∀ x : ℝ, p.2.1 x = θ.1 * max x 0) :
    p ∈ pairAttractionBasin θ := by
  have hθ : 0 < θ.1 := θ.2
  have hθE : (0 : EReal) < (θ.1 : EReal) := EReal.coe_lt_coe_iff.mpr hθ
  change heightStationaryDatum p.1 ∈ initialDataClass (-θ.1) ∧
    heightStationaryDatum p.2 ∈ initialDataClass θ.1
  constructor
  · -- On the left the normalized log density equals θ, and on the right it is zero.
    apply (stationary_height_mem_iff p.1 (-θ.1)).2
    refine ⟨fun h => ((neg_lt_zero.mpr hθ).not_gt h).elim, fun _ => ?_,
      fun h => ((neg_lt_zero.mpr hθ).ne h).elim⟩
    simp only [g2, Real.log_exp, abs_neg, abs_of_pos hθ]
    have hneg (x : NegativeReal) : p.1.1 x / |(x : ℝ)| = θ.1 := by
      rw [hleft, max_eq_left (neg_nonneg.mpr x.2.le), abs_of_neg x.2]
      exact mul_div_cancel_right₀ _ (neg_ne_zero.mpr x.2.ne)
    have hpos (x : PositiveReal) : p.1.1 x / (x : ℝ) = 0 := by
      rw [hleft, max_eq_right (neg_nonpos.mpr x.2.le), mul_zero, zero_div]
    refine ⟨?_, ?_⟩
    · simpa only [hneg] using
        (tendsto_const_nhds : Tendsto (fun _ : NegativeReal => θ.1) negativeInfinity (𝓝 θ.1))
    · have hbound : Filter.limsup
          (fun x : PositiveReal => (↑(p.1.1 x / (x : ℝ)) : EReal)) positiveInfinity ≤ 0 :=
        limsup_le_of_le (by isBoundedDefault)
          (Eventually.of_forall fun x => by rw [hpos x, EReal.coe_zero])
      exact hbound.trans_lt hθE
  · -- On the right the normalized log density equals θ, and on the left it is zero.
    apply (stationary_height_mem_iff p.2 θ.1).2
    refine ⟨fun _ => ?_, fun h => (hθ.not_gt h).elim, fun h => (hθ.ne' h).elim⟩
    simp only [g1, Real.log_exp]
    have hpos (x : PositiveReal) : p.2.1 x / (x : ℝ) = θ.1 := by
      rw [hright, max_eq_left x.2.le]
      exact mul_div_cancel_right₀ _ x.2.ne'
    have hneg (x : NegativeReal) : p.2.1 x / |(x : ℝ)| = 0 := by
      rw [hright, max_eq_right x.2.le, mul_zero, zero_div]
    refine ⟨?_, ?_⟩
    · have hbound : Filter.limsup
          (fun x : NegativeReal => (↑(p.2.1 x / |(x : ℝ)|) : EReal)) negativeInfinity ≤ 0 :=
        limsup_le_of_le (by isBoundedDefault)
          (Eventually.of_forall fun x => by rw [hneg x, EReal.coe_zero])
      exact hbound.trans_lt hθE
    · simpa only [hpos] using
        (tendsto_const_nhds : Tendsto (fun _ : PositiveReal => θ.1) positiveInfinity (𝓝 θ.1))

end PathLaws.KS

end
