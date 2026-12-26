module

public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
import GreensCDRP.Convergence.LocallyUniformOutput
import GreensCDRP.Topology.CICM.Basic
import KPZInvariance.SettingAux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension Filter MeasureTheory
open scoped Topology

/-- In the attraction step of `thm:1f1s.att`, locally uniform convergence of guarded line ratios
and an eventual exponential bound imply convergence of the normalized states. -/
theorem tendsto_state_of_guarded_line_ratios {ι' : Type*}
    (z : GreensCDRP.NormalizedGreenFunction) (F : AppendixC.InitialDatum)
    (r : ι' → AppendixC.NonpositiveTime) (l : Filter ι') (u : ι' → State) (v : State) :
    (∀ᶠ i in l, ∀ x, is_line_source_ratio z F (r i) 0 0 0 x ((u i).1.1 x)) →
    (∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun i x => (u i).1.1 x) v.1.1 l K) →
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ᶠ i in l, ∀ x, (u i).1.1 x ≤ K * Real.exp (c * |x|)) →
    Tendsto u l (𝓝 v) := by
  -- The ratio premise identifies the profiles. The convergence step uses their state properties.
  intro _ hUniform hMajorant
  obtain ⟨K, c, hK, _, hBound⟩ := hMajorant
  let profile (w : State) : C(ℝ, ℝ) := ⟨w.1.1, w.1.2.1⟩
  have hValues : Tendsto (profile ∘ u) l (𝓝 (profile v)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hUniform
  -- Compact-open convergence and the eventual bound give a countably generated coarser filter.
  let bounded : Set ι' := {i | ∀ x, (u i).1.1 x ≤ K * Real.exp (c * |x|)}
  let L : Filter ι' := comap (profile ∘ u) (𝓝 (profile v)) ⊓ 𝓟 bounded
  have hL : l ≤ L := le_inf
    (tendsto_id'.mp (tendsto_comap_iff.mpr hValues)) (le_principal_iff.mpr hBound)
  let : L.IsCountablyGenerated := by dsimp only [L]; infer_instance
  suffices Tendsto u L (𝓝 v) from this.mono_left hL
  apply tendsto_of_seq_tendsto
  intro s hs
  have hSeqValues : Tendsto ((profile ∘ u) ∘ s) atTop (𝓝 (profile v)) :=
    tendsto_comap_iff.mp (hs.mono_right inf_le_left)
  have hSeqBound : ∀ᶠ n in atTop, s n ∈ bounded :=
    tendsto_principal.mp (hs.mono_right inf_le_right)
  have hSeqUniform (J : Set ℝ) (hJ : IsCompact J) :
      TendstoUniformlyOn (fun n x => (u (s n)).1.1 x) v.1.1 atTop J :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hSeqValues J hJ
  -- Multiply the spatial bound by each Gaussian weight and apply dominated convergence.
  have hGaussian (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n => ∫ x, Real.exp (-(a * x ^ 2)) * (u (s n)).1.1 x) atTop
        (𝓝 (∫ x, Real.exp (-(a * x ^ 2)) * v.1.1 x)) := by
    let g : C(ℝ, ℝ) :=
      ⟨fun x => Real.log K + c * |x|, continuous_const.add (continuous_const.mul continuous_abs)⟩
    have hIntegrable : Integrable (fun x : ℝ =>
        Real.exp (-(a * x ^ 2)) * (K * Real.exp (c * |x|))) := by
      have hLinear (x : ℝ) : g x ≤ Real.log K + c * |x| := le_rfl
      have hEnv :=
        KPZInvariance.integrable_gaussian_exp_of_linear_envelope g (Real.log K) c hLinear a ha
      simpa only [g, ContinuousMap.coe_mk, Real.exp_add, Real.exp_log hK] using hEnv
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hIntegrable ?_
    · exact Eventually.of_forall fun n => (GreensCDRP.integrable_cicm (u (s n)).1 ha).1
    · filter_upwards [hSeqBound] with n hn
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) ((u (s n)).1.2.2.1 x))]
        exact mul_le_mul_of_nonneg_left (hn x) (Real.exp_pos _).le
    · exact ae_of_all _ fun x =>
        (tendsto_const_nhds (x := Real.exp (-(a * x ^ 2)))).mul
          ((continuous_eval_const x).continuousAt.tendsto.comp hSeqValues)
  -- The CICM convergence theorem also handles reciprocals using compact positive minima.
  apply tendsto_subtype_rng.mpr
  exact GreensCDRP.tendsto_cicm_of_locallyUniform_and_gaussian hSeqUniform hGaussian

end KPZErgodicity

end
