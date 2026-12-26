module

public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.PositiveHalfLinePoint
import GreensCDRP.KM.GreenHeatReplacementAux2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridLeHeat
import PathLaws.Frozen.KS.HalfLineSHE.GPlusGridTendsto
import PathLaws.Provider.KS.HalfLineSHE.GPlusGridInitialTendstoAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped PathLaws.KS

/-- The grid initial convolutions converge on the positive half-line, as in
Dunlap–Sørensen `eq:dettermconverges` with the starting point restriction of KS-E41. -/
theorem GPlusGrid_initial_tendsto_provider (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∃ hGrid : ∀ (n : ℕ) (y : ℝ),
        IntegrableOn (gridHeatWeight (dyadicMesh n) 0 ⟨t, ht⟩ y x) (positiveOrthant _),
      let f := fun n => gridInitialIntegrand (dyadicMesh n) θ t x ht (hGrid n)
      let g := killedInitialIntegrand σ₊ θ (positiveHalfLinePoint t x ht hx)
      (∀ n, IntegrableOn (f n) (Ioi 0)) ∧ IntegrableOn g (Ioi 0) ∧
      Tendsto (fun n => ∫ y in Ioi 0, f n y) atTop (𝓝 (∫ y in Ioi 0, g y)) := by
  classical
  -- The pointwise kernel limit supplies the integrability witnesses at each mesh.
  choose hGrid hKernel using fun y => GPlusGrid_tendsto t x 0 y ht
  let f := fun n => gridInitialIntegrand (dyadicMesh n) θ t x ht
    (fun y => hGrid y (dyadicMesh n))
  let g := killedInitialIntegrand σ₊ θ (positiveHalfLinePoint t x ht hx)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let bound := fun y => heat t (x - y) * Real.exp (θ * y)
  refine ⟨fun n y => hGrid y (dyadicMesh n), ?_⟩
  change (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
    Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 (∫ y, g y ∂μ))
  -- Specialize the right-hand kernel limit to the dyadic meshes.
  have hMesh : Tendsto dyadicMesh atTop
      (comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) := by
    apply tendsto_comap_iff.mpr
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
      simpa only [inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    · exact Eventually.of_forall fun n => (dyadicMesh n).2
  have hPointwise (y : ℝ) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    have hDatum : Tendsto (fun _ : ℕ => Real.exp (θ * y)) atTop (𝓝 (Real.exp (θ * y))) :=
      tendsto_const_nhds
    simpa only [f, g, gridInitialIntegrand, killedInitialIntegrand, positiveHalfLinePoint,
      one_mul, Function.comp_apply] using ((hKernel y).comp hMesh).mul hDatum
  -- The free heat kernel times the exponential datum is integrable by the Gaussian moment.
  have hBoundIntegrable : Integrable bound μ := by
    have h := (integrable_gaussian_heat_iff ht x (fun y => Real.exp (θ * y))).mp
      (integrable_exp_mul_gaussianReal θ)
    exact (show Integrable bound from by
      simpa only [bound, heat_sub_comm t x] using h).restrict
  -- The bridge probability bound in eq:Gestimate gives domination at each mesh.
  have hBound (n : ℕ) (y : ℝ) : ‖f n y‖ ≤ bound y := by
    obtain ⟨_, hNonneg, hLe⟩ := GPlusGrid_le_heat (dyadicMesh n) t x 0 y ht
    change 0 ≤ GPlusGrid (dyadicMesh n) t x 0 y ht (hGrid y (dyadicMesh n)) at hNonneg
    change GPlusGrid (dyadicMesh n) t x 0 y ht (hGrid y (dyadicMesh n)) ≤
      heat (t - 0) (x - y) at hLe
    dsimp only [f, gridInitialIntegrand, bound]
    rw [sub_zero] at hLe
    rw [Real.norm_of_nonneg (mul_nonneg hNonneg (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hLe (Real.exp_pos _).le
  -- Multiplying the measurable grid kernel by the continuous datum preserves measurability.
  have hMeas (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (GPlusGrid_initial_measurable (dyadicMesh n) t x ht
      (fun y => hGrid y (dyadicMesh n))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  -- The same majorant bounds the limit by continuity of the norm.
  have hLimit : ∀ᵐ y ∂μ, Tendsto (fun n => f n y) atTop (𝓝 (g y)) :=
    Eventually.of_forall hPointwise
  have hLimitIntegrable : Integrable g μ := by
    refine hBoundIntegrable.mono' (aestronglyMeasurable_of_tendsto_ae _ hMeas hLimit)
      (Eventually.of_forall fun y => ?_)
    exact le_of_tendsto' (hPointwise y).norm (fun n => hBound n y)
  -- Apply dominated convergence with Lebesgue measure restricted to the positive half-line.
  exact ⟨fun n => hBoundIntegrable.mono' (hMeas n) (Eventually.of_forall (hBound n)),
    hLimitIntegrable,
    tendsto_integral_of_dominated_convergence bound hMeas hBoundIntegrable
      (fun n => Eventually.of_forall (hBound n)) hLimit⟩

end PathLaws.KS

end
