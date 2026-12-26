module

public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Frozen.KS.GeometryEvolution.OrderedSourcePlane
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.ZProduct
public import PathLaws.Frozen.KS.GeometryEvolution.K

@[expose] public section

namespace PathLaws.KS.GeometryEvolution

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- Fold the full-plane integral onto the ordered source plane by coordinate exchange,
as in Dunlap–Sørensen, `eq:hmonotone-prep`. -/
private theorem fold_ordered_plane (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    IntegrableOn (fun y => f y + f y.swap) orderedSourcePlane ∧
      (∫ y in orderedSourcePlane, (f y + f y.swap)) = ∫ y, f y := by
  -- Coordinate exchange preserves product Lebesgue measure.
  have hf_swap : Integrable (fun y : ℝ × ℝ => f y.swap) := hf.swap
  refine ⟨(hf.add hf_swap).integrableOn, ?_⟩
  have hordered : MeasurableSet orderedSourcePlane :=
    measurableSet_lt measurable_fst measurable_snd
  -- Every vertical section of the diagonal is a singleton of Lebesgue measure zero.
  have hdiag : volume {y : ℝ × ℝ | y.1 = y.2} = 0 := by
    apply Measure.measure_prod_null_of_ae_null
      (measurableSet_eq_fun measurable_fst measurable_snd)
    filter_upwards with x
    have hsection : Prod.mk x ⁻¹' {y : ℝ × ℝ | y.1 = y.2} = {x} := by
      ext y
      exact eq_comm
    change volume (Prod.mk x ⁻¹' {y : ℝ × ℝ | y.1 = y.2}) = 0
    rw [hsection, measure_singleton]
  -- Off the diagonal the complement is the opposite open half-plane.
  let opposite : Set (ℝ × ℝ) := {y | y.2 < y.1}
  have hoff : ∀ᵐ y : ℝ × ℝ ∂volume, y.1 ≠ y.2 := by
    rw [ae_iff]
    simpa only [not_not] using hdiag
  have hcompl : opposite =ᵐ[volume] orderedSourcePlaneᶜ := by
    filter_upwards [hoff] with y hy
    change (y.2 < y.1) = (¬ y.1 < y.2)
    exact propext ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) hy.symm⟩
  -- Swap the coordinates on the opposite half-plane.
  have hswap : (∫ y in orderedSourcePlane, f y.swap) = ∫ y in opposite, f y := by
    have hpres := Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    exact hpres.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f opposite
  -- Add the two halves to recover the full-plane integral.
  rw [integral_add hf.integrableOn hf_swap.integrableOn, hswap,
    setIntegral_congr_set hcompl, integral_add_compl hordered hf]

/-- For a physical height evolution, the increment of the height difference equals
the logarithm of a ratio of positive, integrable ordered source integrals, as in
Dunlap–Sørensen, Proposition 2.3, `eq:hmonotone-prep`. -/
theorem height_difference_ordered_ratio
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (s t : ℝ) (hst : s < t)
    (p : ↥ckpz × ↥ckpz) (x₁ x₂ : ℝ) :
    let F := H (p.1, ⟨(s, t), hst.le⟩)
    let G := H (p.2, ⟨(s, t), hst.le⟩)
    let z₁₂ := zProduct z s t hst x₁ x₂
    let N := fun y => z₁₂ y * k p y + z₁₂ y.swap * k p y.swap
    let D := fun y => z₁₂ y.swap * k p y + z₁₂ y * k p y.swap
    IntegrableOn N orderedSourcePlane ∧ IntegrableOn D orderedSourcePlane ∧
      0 < (∫ y in orderedSourcePlane, N y) ∧
      0 < (∫ y in orderedSourcePlane, D y) ∧
      G.1 x₂ - F.1 x₂ - (G.1 x₁ - F.1 x₁) =
        Real.log ((∫ y in orderedSourcePlane, N y) / (∫ y in orderedSourcePlane, D y)) := by
  -- Expanding k factors each full-plane integrand into integrable convolutions.
  have hprod (xi xj : ℝ) :
      Integrable (fun y => zProduct z s t hst xi xj y * k p y) ∧
      (∫ y, zProduct z s t hst xi xj y * k p y) =
        (∫ y, physicalGreen z t xi s y hst * Real.exp (p.1.1 y)) *
        (∫ y, physicalGreen z t xj s y hst * Real.exp (p.2.1 y)) := by
    have heq : (fun y => zProduct z s t hst xi xj y * k p y) =
        fun y => (physicalGreen z t xi s y.1 hst * Real.exp (p.1.1 y.1)) *
          (physicalGreen z t xj s y.2 hst * Real.exp (p.2.1 y.2)) := by
      funext y
      rw [zProduct, k, Real.exp_add]
      ring
    rw [heq, Measure.volume_eq_prod]
    exact ⟨(hH.2.1 p.1 s t hst xi).1.mul_prod (hH.2.1 p.2 s t hst xj).1,
      integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun y => physicalGreen z t xi s y hst * Real.exp (p.1.1 y))
        (fun y => physicalGreen z t xj s y hst * Real.exp (p.2.1 y))⟩
  -- The reversed Green product is z₁₂ with swapped sources.
  have hrev : ∀ y, zProduct z s t hst x₂ x₁ y = zProduct z s t hst x₁ x₂ y.swap :=
    fun y => mul_comm _ _
  -- Fold both full-plane products and rewrite the denominator using the swapped sources.
  obtain ⟨hN, hNeq⟩ := fold_ordered_plane _ (hprod x₁ x₂).1
  obtain ⟨hD, hDeq⟩ := fold_ordered_plane _ (hprod x₂ x₁).1
  have hnum := hNeq.trans (hprod x₁ x₂).2
  have hden := hDeq.trans (hprod x₂ x₁).2
  simp only [hrev, Prod.swap_swap] at hD hden
  -- Positivity of the convolution factors justifies the logarithm identities.
  obtain ⟨-, hpF₁, hF₁⟩ := hH.2.1 p.1 s t hst x₁
  obtain ⟨-, hpF₂, hF₂⟩ := hH.2.1 p.1 s t hst x₂
  obtain ⟨-, hpG₁, hG₁⟩ := hH.2.1 p.2 s t hst x₁
  obtain ⟨-, hpG₂, hG₂⟩ := hH.2.1 p.2 s t hst x₂
  dsimp only
  refine ⟨hN, hD, ?_, ?_, ?_⟩
  · rw [hnum]
    exact mul_pos hpF₁ hpG₂
  · rw [hden]
    exact mul_pos hpF₂ hpG₁
  · rw [hnum, hden, hF₁, hF₂, hG₁, hG₂, Real.log_div
      (mul_pos hpF₁ hpG₂).ne' (mul_pos hpF₂ hpG₁).ne',
      Real.log_mul hpF₁.ne' hpG₂.ne', Real.log_mul hpF₂.ne' hpG₁.ne']
    ring

end PathLaws.KS.GeometryEvolution

end
