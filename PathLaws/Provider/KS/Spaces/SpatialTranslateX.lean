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

private lemma tendsto_translate_div_atTop {f : ℝ → ℝ} {a x : ℝ}
    (h : Tendsto (fun y : ℝ => f y / y) atTop (𝓝 a)) :
    Tendsto (fun y : ℝ => f (x + y) / y) atTop (𝓝 a) := by
  -- Translation tends to the same end of the real line.
  have hshift : Tendsto (fun y : ℝ => x + y) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_id
  have hcomp : Tendsto (fun y : ℝ => f (x + y) / (x + y)) atTop (𝓝 a) := by
    simpa only [Function.comp_def] using h.comp hshift
  have hdiv : Tendsto (fun y : ℝ => x / y) atTop (𝓝 0) :=
    (tendsto_id : Tendsto (fun y : ℝ => y) atTop atTop).const_div_atTop x
  -- The change of denominator tends to one.
  have hratio : Tendsto (fun y : ℝ => (x + y) / y) atTop (𝓝 1) := by
    have h' : Tendsto (fun y : ℝ => x / y + 1) atTop (𝓝 1) := by
      simpa using hdiv.add_const 1
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp [hy0]
  have hprod := hcomp.mul hratio
  have hfinal : Tendsto (fun y : ℝ => f (x + y) / y) atTop (𝓝 (a * 1)) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-x))] with y hy
    have hypos : 0 < y := (le_max_left 0 (-x)).trans_lt hy
    have hyx : -x < y := (le_max_right 0 (-x)).trans_lt hy
    have hy0 : y ≠ 0 := ne_of_gt hypos
    have hxy : 0 < x + y := by linarith
    have hxy0 : x + y ≠ 0 := ne_of_gt hxy
    field_simp [hy0, hxy0]
  simpa using hfinal

private lemma tendsto_translate_div_atBot {f : ℝ → ℝ} {a x : ℝ}
    (h : Tendsto (fun y : ℝ => f y / y) atBot (𝓝 a)) :
    Tendsto (fun y : ℝ => f (x + y) / y) atBot (𝓝 a) := by
  -- Translation tends to the same end of the real line.
  have hshift : Tendsto (fun y : ℝ => x + y) atBot atBot :=
    tendsto_atBot_add_const_left atBot x tendsto_id
  have hcomp : Tendsto (fun y : ℝ => f (x + y) / (x + y)) atBot (𝓝 a) := by
    simpa only [Function.comp_def] using h.comp hshift
  have hdiv : Tendsto (fun y : ℝ => x / y) atBot (𝓝 0) :=
    (tendsto_id : Tendsto (fun y : ℝ => y) atBot atBot).const_div_atBot x
  -- The change of denominator tends to one.
  have hratio : Tendsto (fun y : ℝ => (x + y) / y) atBot (𝓝 1) := by
    have h' : Tendsto (fun y : ℝ => x / y + 1) atBot (𝓝 1) := by
      simpa using hdiv.add_const 1
    refine h'.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := ne_of_lt hy
    field_simp [hy0]
  have hprod := hcomp.mul hratio
  have hfinal : Tendsto (fun y : ℝ => f (x + y) / y) atBot (𝓝 (a * 1)) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_lt_atBot (min 0 (-x))] with y hy
    have hyneg : y < 0 := hy.trans_le (min_le_left 0 (-x))
    have hyx : y < -x := hy.trans_le (min_le_right 0 (-x))
    have hy0 : y ≠ 0 := ne_of_lt hyneg
    have hxy : x + y < 0 := by linarith
    have hxy0 : x + y ≠ 0 := ne_of_lt hxy
    field_simp [hy0, hxy0]
  simpa using hfinal

end OpenMathHelpers

/-- S, eq. (taudef) defines translation, and eqs. (Ythetadef) and (Xthetadef)
define the slope and strict-increase conditions. Preservation follows by reusing
the Gaussian carrier lemma, carrying all four slope limits through the shift,
and applying strict increase at the shifted points. -/
theorem spatialTranslate_X_provider (θ : Set.Ioi (0 : ℝ)) (x : ℝ)
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) (hp : p ∈ X θ) :
    spatialTranslatePair x p ∈ X θ := by
  -- Preserve both end slopes, then translate the strictly increasing difference.
  rcases hp with ⟨⟨h₁, h₂, h₃, h₄⟩, hm⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_translate_div_atTop (x := x) h₁)
  · simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_translate_div_atBot (x := x) h₂)
  · simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_translate_div_atTop (x := x) h₃)
  · simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate] using
      (OpenMathHelpers.tendsto_translate_div_atBot (x := x) h₄)
  · intro a b hab
    simpa [spatialTranslatePair, spatialTranslateHeight, spatialTranslate] using
      hm (show x + a < x + b by linarith)

end PathLaws.KS
end
