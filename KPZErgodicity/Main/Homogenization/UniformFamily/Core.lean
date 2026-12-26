module

public import KPZErgodicity.Main.Homogenization.UniformFamily.Rescaling
public import KPZErgodicity.Main.Homogenization.UniformFamily.Laplace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter UniformFamily
open scoped Topology ENNReal

-- Choose the scale once for the whole family and time strip. Any height
-- satisfying the height evolution at that scale then obeys the same estimate.
private theorem family_height_uniform (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (A : Set HomogenizationPotential)
    (hA : UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)))
    (T C δ : ℝ) (hT : 0 < T) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ (ha : 0 < a) (U : A) (t : Set.Ioi (0 : ℝ)), t.1 ≤ T →
      ∀ x : ℝ, |x| ≤ C → ∀ h : ℝ → ℝ,
        is_height_evolution g.1 (a * t.1) 0 (mul_pos ha t.2).le
          (homogenizationInitialHeight U.1 ⟨a⁻¹, inv_pos.mpr ha⟩) h →
        |a⁻¹ * h (a * x) + hopfLaxReadout U.1 t x| ≤ δ := by
  -- Match the shape tolerance to the deterministic estimate before choosing the scale.
  obtain ⟨η, hη, hlap⟩ := uniform_laplace A hA T (δ / 3) hT (by positivity)
  filter_upwards [green_error g hshape T C η hT hC hη, hlap,
    homogenization_prefactor_uniform ⟨1, zero_lt_one⟩ (δ / 3) (by positivity)] with a he hl hp
  intro ha U t ht x hx h hh
  -- The affine formula supplies the integrability required for both integral comparisons.
  let F := fun w : ℝ => -(w ^ 2 / 2 + U.1.1 (x + Real.sqrt t.1 * w)) +
    greenShapeLogError g ⟨(0, a * (x + Real.sqrt t.1 * w), a * t.1, a * x),
      (mul_pos ha t.2).le⟩ / a
  obtain ⟨hi, _, hv⟩ := height_rescaled g U.1 t a x ha h hh
  have herr : ∀ w : ℝ, |F w - (-(w ^ 2 / 2 + U.1.1 (x + Real.sqrt t.1 * w)))| ≤
      η * (1 + w ^ 2) := by
    intro w
    dsimp only [F]
    rw [add_sub_cancel_left]
    exact he ha t ht x hx w
  have hlog := (hl U t ht x F herr hi).2
  -- Cancel the Green centering against the time shift in the target.
  let I := ∫ w : ℝ, Real.exp (a * F w)
  have hid : a⁻¹ * h (a * x) + hopfLaxReadout U.1 t x =
      Real.log a / a - Real.log (Real.sqrt (2 * Real.pi * (a * 1))) / a +
        (Real.log I / a - (t.1 / 24 - hopfLaxReadout U.1 t x)) := by
    change h (a * x) = Real.log a - Real.log (Real.sqrt (2 * Real.pi * (a * 1))) -
      a * t.1 / 24 + Real.log I at hv
    rw [hv]
    field_simp
    ring
  rw [hid]
  have hgauss : |Real.log (Real.sqrt (2 * Real.pi * (a * 1))) / a| ≤ δ / 3 := hp.2.2
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hp.2.1 hgauss)) hlog).trans (by linarith))

/-- Joint family-uniform strengthening of `cor:StHom` (Astra §3A–B, Recommendation 1).
One choice of evolutions works for every uniformly equicontinuous family on compact spatial
sets and all positive times up to each horizon. -/
theorem stochastic_homogenization_uniform_family_core
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      ∃ H : HomogenizationPotential →
          Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ (U : HomogenizationPotential) (t ε : Set.Ioi (0 : ℝ)),
          is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (H U t ε)) ∧
        ∀ A : Set HomogenizationPotential,
          UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)) →
          ∀ T : ℝ, 0 < T → ∀ K : Set ℝ, IsCompact K →
            Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
              ⨆ U : A, ⨆ t : Set.Ioi (0 : ℝ), ⨆ _ : t.1 ≤ T,
                homogenizationCompactError U.1 t (H U.1 t) K ε)
              (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) := by
  -- Take the common event and choose the coupled heights before quantifying over families.
  filter_upwards [green_shape P W hW Z hZ, homogenization_global_height_family P W hW Z hZ]
    with ω hs hh
  obtain ⟨hg, hshape⟩ := hs
  obtain ⟨H, hH⟩ := hh
  refine ⟨H, hH, ?_⟩
  intro A hA T hT K hK
  -- Pass from the large-scale bound on a bounded interval to small positive ε.
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hinv : Tendsto (fun ε : Set.Ioi (0 : ℝ) => ε.1⁻¹)
      (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_comap
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  let r : ℝ≥0∞ := min η 1
  have hrpos : 0 < r := lt_min hη zero_lt_one
  have hrfinite : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top)
  have hr : 0 < r.toReal := ENNReal.toReal_pos hrpos.ne' hrfinite
  filter_upwards [hinv.eventually (family_height_uniform ⟨Z ω, hg⟩
    (hshape 1 (by norm_num)) A hA T C r.toReal hT hC.le hr)] with ε he
  -- Bound all four suprema by the same threshold, also covering empty families or compacts.
  refine iSup_le fun U => iSup_le fun t => iSup_le fun ht => ?_
  unfold homogenizationCompactError
  refine iSup_le fun x => ?_
  have hx : |x.1| ≤ C := by simpa only [Real.norm_eq_abs] using hbound x.1 x.2
  have hevol : is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
      (mul_pos (inv_pos.mpr ε.2) t.2).le
      (homogenizationInitialHeight U.1 ⟨(ε.1⁻¹)⁻¹, inv_pos.mpr (inv_pos.mpr ε.2)⟩)
      (H U.1 t ε) := by
    simpa only [inv_inv] using hH U.1 t ε
  have hpoint : |ε.1 * H U.1 t ε (ε.1⁻¹ * x.1) + hopfLaxReadout U.1 t x.1| ≤ r.toReal := by
    simpa only [inv_inv] using he (inv_pos.mpr ε.2) U t ht x.1 hx _ hevol
  exact (ENNReal.ofReal_le_ofReal hpoint).trans
    ((ENNReal.ofReal_toReal hrfinite).le.trans (min_le_left _ _))

end KPZErgodicity

end
