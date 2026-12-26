module

public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
import KPZErgodicity.AppendixC.Provider.InitialData.StationaryDatumMemInitialDataClassIff

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity Set
open scoped Topology

/-- JRS `specialW`, via `stationary_datum_mem_initial_data_class_iff_provider`.
A continuous height with the same nonzero slope at both ends gives an admissible line datum. -/
theorem height_stationary_datum_mem (f : HeightProfile) (lam : ℝ) (hne : lam ≠ 0)
    (hplus : Tendsto (fun x : ℝ => f.1 x / x) atTop (𝓝 lam))
    (hminus : Tendsto (fun x : ℝ => f.1 x / x) atBot (𝓝 lam)) :
    heightStationaryDatum f ∈ AppendixC.initialDataClass lam := by
  let g : ℝ → AppendixC.PositiveReal := fun x => ⟨Real.exp (f.1 x), Real.exp_pos _⟩
  have hg : Measurable g := (Real.continuous_exp.comp f.2.1).measurable.subtype_mk
  -- On compacts the logarithm is the continuous input height.
  have hlog : AppendixC.locally_bounded_log g := by
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image f.2.1).isBounded.bddAbove
    obtain ⟨N, hN⟩ := (hK.image f.2.1).isBounded.bddBelow
    refine ⟨max |M| |N|, fun x hx => ?_⟩
    change |Real.log (Real.exp (f.1 x))| ≤ _
    rw [Real.log_exp, abs_le]
    have hlow : -(max |M| |N|) ≤ N := by
      simpa only [neg_neg] using neg_le_neg ((neg_le_abs N).trans (le_max_right |M| |N|))
    exact ⟨hlow.trans (hN ⟨x, hx, rfl⟩),
      (hM ⟨x, hx, rfl⟩).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  change AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam
  apply (AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg hlog).2
  have hright : Tendsto (fun x : AppendixC.PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      AppendixC.positiveInfinity (𝓝 lam) := by
    have hval : Tendsto (Subtype.val : AppendixC.PositiveReal → ℝ)
        AppendixC.positiveInfinity atTop := tendsto_comap
    have hr := hplus.comp hval
    change Tendsto (fun x : AppendixC.PositiveReal => f.1 x / (x : ℝ))
      AppendixC.positiveInfinity (𝓝 lam) at hr
    simpa only [g, Real.log_exp] using hr
  have hleft : Tendsto (fun x : AppendixC.NegativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
      AppendixC.negativeInfinity (𝓝 (-lam)) := by
    have hval : Tendsto (Subtype.val : AppendixC.NegativeReal → ℝ)
        AppendixC.negativeInfinity atBot := tendsto_comap
    have hneg := (hminus.comp hval).neg
    convert hneg using 1
    funext x
    simp only [g, Real.log_exp, abs_of_neg x.2, div_neg, Function.comp_apply]
  -- Dividing by the absolute value reverses the slope on the negative ray.
  let : NeBot AppendixC.positiveInfinity := by
    rw [AppendixC.positiveInfinity, ← atTop_Ioi_eq]
    infer_instance
  let : NeBot AppendixC.negativeInfinity := by
    rw [AppendixC.negativeInfinity, ← atBot_Iio_eq]
    infer_instance
  refine ⟨fun hp => ⟨?_, hright⟩, fun hm => ⟨?_, ?_⟩, fun he => (hne he).elim⟩
  · exact ((continuous_coe_real_ereal.continuousAt.tendsto.comp hleft).limsup_eq).trans_lt
      (EReal.coe_lt_coe_iff.mpr (neg_lt_self hp))
  · rwa [abs_of_neg hm]
  · exact ((continuous_coe_real_ereal.continuousAt.tendsto.comp hright).limsup_eq).trans_lt
      (EReal.coe_lt_coe_iff.mpr (hm.trans (abs_pos.mpr hne)))


end PathLaws.KS

end
