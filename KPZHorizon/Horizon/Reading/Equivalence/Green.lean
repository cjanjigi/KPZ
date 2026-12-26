module

public import KPZHorizon.Horizon.Reading.Definitions.Busemann
public import KPZHorizon.Frozen.SHE.Green.SheGreenShiftInvariant
public import KPZHorizon.Frozen.SHE.Green.SheGreenReflectionInvariant
public import KPZHorizon.Frozen.SHE.Green.SheGreenScalingInvariant
public import KPZHorizon.Frozen.SHE.Green.SheGreenSecondMomentLe

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The reading formulas use the same domains, measures and witnesses.
Each application checks the complete statement against its corresponding export.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- Theorem 3.1(i). Apply the frozen result to the data of the Green model. -/
theorem she_green_shift_invariant_reading {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (u a : ℝ) :
    IdentDistrib (fun ω => sheGreen (M.Z ω) M.β)
      (fun ω => sheShiftedGreen (M.Z ω) M.β u a) M.P M.P :=
  @KPZHorizon.she_green_shift_invariant Ω _ M.P M.probability M.W M.whiteNoise
    M.Z M.greenField M.β M.positive u a

/-- Theorem 3.1(ii). Apply the frozen result to the data of the Green model. -/
theorem she_green_reflection_invariant_reading {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) :
    IdentDistrib (fun ω => sheGreen (M.Z ω) M.β)
      (fun ω => sheReflectedGreen (M.Z ω) M.β) M.P M.P :=
  @KPZHorizon.she_green_reflection_invariant Ω _ M.P M.probability M.W M.whiteNoise
    M.Z M.greenField M.β M.positive

/-- Theorem 3.1(iii). Apply the frozen result to the data of the Green model. -/
theorem she_green_scaling_invariant_reading {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (lam : ℝ) (hlam : 0 < lam) :
    IdentDistrib (fun ω => sheGreen (M.Z ω) M.β)
      (fun ω => sheRescaledGreen (M.Z ω) M.β lam hlam) M.P M.P :=
  @KPZHorizon.she_green_scaling_invariant Ω _ M.P M.probability M.W M.whiteNoise
    M.Z M.greenField M.β M.positive lam hlam

/-- Theorem 3.1(iv). Apply the frozen result to the data of the Green model. -/
theorem she_green_second_moment_le_reading {Ω : Type*} [MeasurableSpace Ω]
    (M : GreenModel Ω) (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x t y : ℝ) (hst : s < t), t - s ≤ T₀ →
      Integrable (fun ω => sheGreen (M.Z ω) M.β ⟨(s, x, t, y), hst⟩ ^ 2) M.P ∧
      (∫ ω, sheGreen (M.Z ω) M.β ⟨(s, x, t, y), hst⟩ ^ 2 ∂M.P) ≤
        C * heat (t - s) (y - x) ^ 2 :=
  @KPZHorizon.she_green_second_moment_le Ω _ M.P M.probability M.W M.whiteNoise
    M.Z M.greenField M.β M.positive T₀ hT₀

end

end KPZHorizon.Horizon.Reading.Transfer
