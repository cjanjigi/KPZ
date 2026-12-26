module

public import PathLaws.Polymer.OCY.OcyClassicalDetour
public import PathLaws.Polymer.OCY.OcyInnerVerticalTails
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail
open PathLaws.Polymer.OCY

/-- With BCF `eq5.11` as contour context, this derived helper in the approved replacement route sends the truncation to infinity and moves the right edge, using the finite rectangle identity `bcf_truncated_detour_right_shift` and the `eqnest` tail and connector bounds `bcf_inner_vertical_integrable` and `bcf_horizontal_inner_connector_vanishes` (Astra §6). -/
theorem bcf_detour_right_shift (N : ℕ) (τ u : PositiveTime) (v v' : ℂ)
    (L R δ : ℝ) (hL : 1 / 2 ≤ L) (hLR : L ≤ R) (hδ : 0 < δ)
    (hline : 0 < v.re + L - v'.re)
    (hstrip : ∀ s : ℂ, s.re ∈ Icc (1 / 2) R → s.im ∈ Icc (-δ) δ → v + s - v' ≠ 0) :
    let F (x y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u v v' ((x : ℂ) + (y : ℂ) * Complex.I)
    let D (r : ℝ) :=
      Complex.I * (∫ y in Iic (-δ), F r y) - (∫ x in (1 / 2 : ℝ)..r, F x (-δ)) +
        Complex.I * (∫ y in (-δ)..δ, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..r, F x δ) +
        Complex.I * (∫ y in Ioi δ, F r y)
    (∀ r ∈ Icc L R,
      IntegrableOn (F r) (Iic (-δ)) ∧
      IntervalIntegrable (fun x => F x (-δ)) volume (1 / 2) r ∧
      IntervalIntegrable (fun y => F (1 / 2) y) volume (-δ) δ ∧
      IntervalIntegrable (fun x => F x δ) volume (1 / 2) r ∧
      IntegrableOn (F r) (Ioi δ)) ∧ D R = D L := by
  intro F D
  -- Integrability on the vertical tails follows from the positive real gap.
  have hv (r : ℝ) (hr : r ∈ Icc L R) :
      IntegrableOn (F r) (Iic (-δ)) ∧ IntegrableOn (F r) (Ioi δ) := by
    apply bcf_inner_vertical_integrable N τ u v v' r δ hδ
    linarith [hr.1]
  -- The finite rectangle supplies all three compact pieces.
  have ht := bcf_truncated_detour_right_shift N τ u v v' L R δ δ hL hLR hδ le_rfl hline hstrip
  refine ⟨?_, ?_⟩
  · intro r hr
    exact ⟨(hv r hr).1, (ht.1 r hr).2.1, (ht.1 r hr).2.2.1,
      (ht.1 r hr).2.2.2.1, (hv r hr).2⟩
  -- The truncated vertical integrals converge to their improper integrals.
  let DT (T r : ℝ) : ℂ :=
    Complex.I * (∫ y in (-T)..(-δ), F r y) - (∫ x in (1 / 2 : ℝ)..r, F x (-δ)) +
      Complex.I * (∫ y in (-δ)..δ, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..r, F x δ) +
      Complex.I * (∫ y in δ..T, F r y)
  have hd (r : ℝ) (hr : r ∈ Icc L R) : Tendsto (fun T => DT T r) atTop (𝓝 (D r)) := by
    have hneg := intervalIntegral_tendsto_integral_Iic (-δ) (hv r hr).1 tendsto_neg_atTop_atBot
    have hpos := intervalIntegral_tendsto_integral_Ioi δ (hv r hr).2 tendsto_id
    simpa only [DT, D, id_eq] using (((((hneg.const_mul Complex.I).sub tendsto_const_nhds).add
      tendsto_const_nhds).add tendsto_const_nhds).add (hpos.const_mul Complex.I))
  -- Both horizontal connectors vanish, so uniqueness of limits closes the shift.
  obtain ⟨Y, hY, hi, hup, hlo⟩ := bcf_horizontal_inner_connector_vanishes N τ u v v' L R hLR
  have hz : Tendsto (fun T : ℝ => DT T R - DT T L) atTop (𝓝 0) := by
    have hc : Tendsto (fun T : ℝ => (∫ x in L..R, F x T) - (∫ x in L..R, F x (-T))) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using hup.sub (hlo.comp tendsto_neg_atTop_atBot)
    apply hc.congr'
    filter_upwards [eventually_ge_atTop δ] with T hT
    exact (bcf_truncated_detour_right_shift N τ u v v' L R δ T hL hLR hδ hT hline hstrip).2.2.2.symm
  have heq := tendsto_nhds_unique ((hd R ⟨hLR, le_rfl⟩).sub (hd L ⟨le_rfl, hLR⟩)) hz
  exact sub_eq_zero.mp heq

end KPZErgodicity.GridTail
