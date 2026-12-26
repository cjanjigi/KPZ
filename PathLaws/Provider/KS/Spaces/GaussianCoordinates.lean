module

public import PathLaws.Provider.KS.Spaces.GaussianCoordinatesAux
public import GreensCDRP.Topology.Provider.CICMTopologyPolish
public import PathLaws.Provider.KS.Spaces.SpatialCenterMem
public import PathLaws.Provider.KS.Mixing.WeightedMemCicm

@[expose] public section

namespace PathLaws.Provider

open MeasureTheory Topology GreensCDRP
open PathLaws.KS

private theorem continuous_cicm_value :
    Continuous[cicmTopology, _] (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
  continuous_iff_le_induced.mpr cicmTopology_le_induced_val

private theorem continuous_cicm_gaussian (a : {a : ℝ // 0 < a}) :
    Continuous[cicmTopology, _] (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x) :=
  continuous_iff_le_induced.mpr (cicmTopology_le_induced_gauss a)

private theorem continuous_ckpz_value :
    Continuous[ckpzTopology, _] (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem continuous_ckpz_gaussian (a : {a : ℝ // 0 < a}) :
    Continuous[ckpzTopology, _] (fun f : ↥ckpz => ∫ x : ℝ,
      Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) := by
  apply continuous_iff_le_induced.mpr
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_right.trans (iInf_le _ a)

/-- S, eq. (taudef) defines translation. Joint continuity on CICM is derived in Lean
from the wider-Gaussian argument and the topology in S, lines 802–807. -/
theorem continuous_cicm_translate :
    Continuous[@instTopologicalSpaceProd ℝ ↥cicm inferInstance cicmTopology, cicmTopology]
      (fun p : ℝ × ↥cicm => (⟨fun x => p.2.1 (p.1 + x), cicm_translate_mem p.1 p.2⟩ : ↥cicm)) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let _ : PolishSpace ↥cicm := GreensCDRP.Provider.cicm_topology_polish.2
  have hF := continuous_cicm_value.comp (continuous_snd : Continuous (Prod.snd : ℝ × ↥cicm → ↥cicm))
  apply continuous_cicm_of_coordinates
  · -- Evaluate the input density at the jointly varying spatial point.
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hF.comp continuous_fst).eval ((continuous_fst.comp continuous_fst).add continuous_snd)
  · -- The unshifted wider Gaussian mass is continuous in the input density.
    intro a
    exact (continuous_cicm_translated_gaussian Prod.fst Prod.snd continuous_fst hF a.2
      ((continuous_cicm_gaussian ⟨a.1 / 2, half_pos a.2⟩).comp continuous_snd)).2

/-- S, eq. (taudef) defines translation. Joint CKPZ continuity is derived in Lean
using the topology and exp/log correspondence in S, lines 802–807. -/
theorem continuous_ckpz_translate {α : Type*} [TopologicalSpace α]
    (c : α → ℝ) (F : α → ↥ckpz)
    (hc : Continuous c) (hF : Continuous[_, ckpzTopology] F) :
    Continuous[_, ckpzTopology] (fun t =>
      (⟨spatialTranslate (c t) (F t).1, spatialTranslate_mem_provider (c t) (F t)⟩ : ↥ckpz)) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let _ : TopologicalSpace ↥ckpz := ckpzTopology
  have hp : Continuous (fun t => (c t, expCKPZ (F t))) :=
    hc.prodMk (continuous_expCKPZ.comp hF)
  -- Transport translation through the exponential and logarithm homeomorphism.
  have ht := continuous_logCICM.comp (continuous_cicm_translate.comp hp)
  refine ht.congr (fun t => Subtype.ext (funext fun x => ?_))
  exact Real.log_exp ((F t).1 (c t + x))

/-- S, eq. (pidef) defines centering and S, lines 814–818 give its range. Its continuity
is derived in Lean using the topology and exp/log inputs in S, lines 802–807. -/
theorem continuous_ckpz_center {α : Type*} [TopologicalSpace α]
    (c : α → ℝ) (F : α → ↥ckpz)
    (hc : Continuous c) (hF : Continuous[_, ckpzTopology] F) :
    Continuous[_, ckpzTopology] (fun t =>
      (⟨spatialCenter (c t) (F t).1, spatialCenter_mem_provider (c t) (F t)⟩ : ↥ckpz)) := by
  let _ : TopologicalSpace ↥ckpz := ckpzTopology
  let T : α → ↥ckpz := fun t =>
    ⟨spatialTranslate (c t) (F t).1, spatialTranslate_mem_provider (c t) (F t)⟩
  have hT : Continuous[_, ckpzTopology] T := continuous_ckpz_translate c F hc hF
  -- Joint evaluation gives continuity of the height being subtracted.
  have he : Continuous (fun t => (F t).1 (c t)) :=
    (continuous_ckpz_value.comp hF).eval hc
  apply continuous_ckpz_of_coordinates
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_ckpz_value.comp hT).comp continuous_fst |>.eval continuous_snd).sub
      (he.comp continuous_fst)
  · intro a
    -- Subtracting a constant from the height scales its Gaussian integral.
    have heq (t : α) : (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
        Real.exp (spatialCenter (c t) (F t).1 x)) =
        Real.exp (-(F t).1 (c t)) * (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
          Real.exp ((T t).1 x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-(a.1 * x ^ 2)) * Real.exp ((T t).1 x - (F t).1 (c t)) = _
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    change Continuous (fun t => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
      Real.exp (spatialCenter (c t) (F t).1 x))
    simp_rw [heq]
    exact (Real.continuous_exp.comp he.neg).mul ((continuous_ckpz_gaussian a).comp hT)

/-- S, eq. (Vdef) and eq. (tildeVdef) define log mixtures. Continuity of the underlying
density-level weighted sum is a Lean derivation using the topology and exp/log inputs
in S, lines 802–807. -/
theorem continuous_cicm_weighted_sum {α : Type*} [TopologicalSpace α]
    (w : α → Set.Icc (0 : ℝ) 1) (F G : α → ↥cicm)
    (hw : Continuous w) (hF : Continuous[_, cicmTopology] F) (hG : Continuous[_, cicmTopology] G) :
    Continuous[_, cicmTopology] (fun t =>
      (⟨fun x => (w t).1 * (F t).1 x + (1 - (w t).1) * (G t).1 x,
        weighted_mem_cicm_provider (F t) (G t) (w t).1 (1 - (w t).1)
          (w t).2.1 (sub_nonneg.mpr (w t).2.2) (by linarith)⟩ : ↥cicm)) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  have hw₁ : Continuous (fun t => (w t).1) := continuous_subtype_val.comp hw
  have hw₂ : Continuous (fun t => 1 - (w t).1) := continuous_const.sub hw₁
  apply continuous_cicm_of_coordinates
  · -- Joint evaluation and the real linear operations give compact-open continuity.
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hf := ((continuous_cicm_value.comp hF).comp continuous_fst).eval continuous_snd
    have hg := ((continuous_cicm_value.comp hG).comp continuous_fst).eval continuous_snd
    exact ((hw₁.comp continuous_fst).mul hf).add ((hw₂.comp continuous_fst).mul hg)
  · intro a
    -- Integrability of both coordinates allows linearity of the integral.
    have heq (t : α) : (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
        ((w t).1 * (F t).1 x + (1 - (w t).1) * (G t).1 x)) =
        (w t).1 * (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * (F t).1 x) +
          (1 - (w t).1) * (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * (G t).1 x) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_cicm (F t) a.2).const_mul (w t).1)
          ((integrable_cicm (G t) a.2).const_mul (1 - (w t).1))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by dsimp only; ring
    change Continuous (fun t => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) *
      ((w t).1 * (F t).1 x + (1 - (w t).1) * (G t).1 x))
    simp_rw [heq]
    exact (hw₁.mul ((continuous_cicm_gaussian a).comp hF)).add
      (hw₂.mul ((continuous_cicm_gaussian a).comp hG))

end PathLaws.Provider

end
