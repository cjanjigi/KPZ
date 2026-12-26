module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.Spaces.SpatialTranslateHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeightTuple
public import PathLaws.Frozen.KS.Spaces.SpatialTranslatePair
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Frozen.KS.Spaces.Y
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.X0


@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

namespace OpenMathHelpers

private lemma tendsto_recenter_div_atTop (f : ℝ → ℝ) (c a : ℝ)
    (h : Tendsto (fun y : ℝ => f y / y) atTop (𝓝 a)) :
    Tendsto (fun y : ℝ => (f (y + c) - f c) / y) atTop (𝓝 a) := by
  have hconst (d : ℝ) : Tendsto (fun y : ℝ => d / y) atTop (𝓝 0) := by
    have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using hi.const_mul d
  have hshift : Tendsto (fun y : ℝ => y + c) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - c)] with y hy
    linarith
  have hcomp : Tendsto (fun y : ℝ => f (y + c) / (y + c)) atTop (𝓝 a) :=
    h.comp hshift
  have hratio : Tendsto (fun y : ℝ => (y + c) / y) atTop (𝓝 1) := by
    have hadd : Tendsto (fun y : ℝ => 1 + c / y) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hconst c)
    have heq : (fun y : ℝ => 1 + c / y) =ᶠ[atTop]
        (fun y : ℝ => (y + c) / y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      field_simp [ne_of_gt hy]
    have hr := hadd.congr' heq
    simpa using hr
  have hshifted : Tendsto (fun y : ℝ => f (y + c) / y) atTop (𝓝 a) := by
    have hmul : Tendsto
        (fun y : ℝ => (f (y + c) / (y + c)) * ((y + c) / y))
        atTop (𝓝 (a * 1)) := hcomp.mul hratio
    have heq :
        (fun y : ℝ => (f (y + c) / (y + c)) * ((y + c) / y)) =ᶠ[atTop]
          (fun y : ℝ => f (y + c) / y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_gt_atTop (-c)] with y hy hcy
      have hyc : y + c ≠ 0 := by
        have hpos : 0 < y + c := by linarith
        exact ne_of_gt hpos
      field_simp [ne_of_gt hy, hyc]
    have hr := hmul.congr' heq
    simpa using hr
  simpa only [sub_div, sub_zero] using hshifted.sub (hconst (f c))

private lemma tendsto_recenter_div_atBot (f : ℝ → ℝ) (c a : ℝ)
    (h : Tendsto (fun y : ℝ => f y / y) atBot (𝓝 a)) :
    Tendsto (fun y : ℝ => (f (y + c) - f c) / y) atBot (𝓝 a) := by
  have hconst (d : ℝ) : Tendsto (fun y : ℝ => d / y) atBot (𝓝 0) := by
    have hi : Tendsto (fun y : ℝ => y⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atBot_zero
    simpa [div_eq_mul_inv] using hi.const_mul d
  have hshift : Tendsto (fun y : ℝ => y + c) atBot atBot := by
    refine tendsto_atBot.2 ?_
    intro b
    filter_upwards [eventually_le_atBot (b - c)] with y hy
    linarith
  have hcomp : Tendsto (fun y : ℝ => f (y + c) / (y + c)) atBot (𝓝 a) :=
    h.comp hshift
  have hratio : Tendsto (fun y : ℝ => (y + c) / y) atBot (𝓝 1) := by
    have hadd : Tendsto (fun y : ℝ => 1 + c / y) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hconst c)
    have heq : (fun y : ℝ => 1 + c / y) =ᶠ[atBot]
        (fun y : ℝ => (y + c) / y) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      field_simp [ne_of_lt hy]
    have hr := hadd.congr' heq
    simpa using hr
  have hshifted : Tendsto (fun y : ℝ => f (y + c) / y) atBot (𝓝 a) := by
    have hmul : Tendsto
        (fun y : ℝ => (f (y + c) / (y + c)) * ((y + c) / y))
        atBot (𝓝 (a * 1)) := hcomp.mul hratio
    have heq :
        (fun y : ℝ => (f (y + c) / (y + c)) * ((y + c) / y)) =ᶠ[atBot]
          (fun y : ℝ => f (y + c) / y) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ),
        eventually_lt_atBot (-c)] with y hy hcy
      have hyc : y + c ≠ 0 := by
        have hneg : y + c < 0 := by linarith
        exact ne_of_lt hneg
      field_simp [ne_of_lt hy, hyc]
    have hr := hmul.congr' heq
    simpa using hr
  simpa only [sub_div, sub_zero] using hshifted.sub (hconst (f c))

end OpenMathHelpers

/-- S, eq. (Y0thetadef) and eq. (pidef): center each coordinate and preserve slopes. The pinned-image clauses use `spatialCenter_pinned` (S, lines 816–818); slope preservation follows by the limit calculation for eq. (Ythetadef). -/
theorem spatialCenter_Y0_provider (θ : Set.Ioi (0 : ℝ)) (x : ℝ)
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ Y θ) :
    spatialCenterPair x p ∈ Y0 θ := by
  -- The limit argument for eq. (Ythetadef) preserves each end slope under centering.
  have hY : spatialCenterPair x p ∈ Y θ := by
    simp only [Y, mem_ofPred_eq,
      spatialCenterPair] at hp ⊢
    rcases hp with ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [spatialCenterHeight, spatialCenter, add_comm] using
        (PathLaws.KS.OpenMathHelpers.tendsto_recenter_div_atTop _ x _ h₁)
    · simpa [spatialCenterHeight, spatialCenter, add_comm] using
        (PathLaws.KS.OpenMathHelpers.tendsto_recenter_div_atBot _ x _ h₂)
    · simpa [spatialCenterHeight, spatialCenter, add_comm] using
        (PathLaws.KS.OpenMathHelpers.tendsto_recenter_div_atTop _ x _ h₃)
    · simpa [spatialCenterHeight, spatialCenter, add_comm] using
        (PathLaws.KS.OpenMathHelpers.tendsto_recenter_div_atBot _ x _ h₄)
  -- The pinned-image statement at eq. (CKPZ0def), lines 816–818, applies to both coordinates.
  have hpinned₁ := spatialCenter_pinned x p.1
  have hpinned₂ := spatialCenter_pinned x p.2
  -- Centering subtracts the value at the origin, so both images are pinned.
  change spatialCenterPair x p ∈ Y θ ∧
    (spatialCenterPair x p).1 ∈ pinned ∧ (spatialCenterPair x p).2 ∈ pinned
  exact ⟨hY, hpinned₁, hpinned₂⟩

end PathLaws.KS
end
