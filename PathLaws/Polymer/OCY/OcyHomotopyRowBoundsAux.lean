module

public import PathLaws.Polymer.OCY.OcyHomotopyKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

open Set PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

/-- In BCF `PFeqCwKPZ`, the speed bound of `bcf_steep_chart_geometry`
extends to a Lipschitz bound by joining the pieces of `bcf_steep_chart_data`. -/
theorem bcf_steep_chart_lipschitz (θ : Ici (1 : ℝ)) :
    LipschitzWith 2 (bcfSteepChart θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (bcfSteepChart θ x)]
    exact this y x (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨n, a, ha, h₀, h₁, hc, hs⟩ := bcf_steep_chart_data θ x y hxy
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have heq : bcfSteepChartHomotopy θ 1 = bcfSteepChart θ := by
    funext r
    simp [bcfSteepChartHomotopy]
  have hcont := heq ▸ hc 1 hone
  have hsmooth i := heq ▸ hs 1 hone i
  -- The derivative bound gives the Lipschitz bound on each smooth piece,
  -- extending to its two ends by continuity.
  have hp (i : Fin (n + 1)) :
      LipschitzOnWith 2 (bcfSteepChart θ) (Icc (a i.castSucc) (a i.succ)) := by
    have hi : a i.castSucc < a i.succ := ha Fin.castSucc_lt_succ
    rw [← closure_Ioo hi.ne]
    apply LipschitzOnWith.closure hcont.continuousOn
    exact (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht => ((hsmooth i).differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2))
      (fun t _ => (bcf_steep_chart_geometry θ).2.2 t)
  have htel (i : Fin (n + 2)) :
      dist (bcfSteepChart θ x) (bcfSteepChart θ (a i)) ≤ 2 * (a i - x) := by
    induction i using Fin.induction with
    | zero => simp [h₀]
    | succ i ih =>
      have hi := ha.monotone (Fin.castSucc_le_succ i)
      have hp' := (hp i).dist_le_mul _ (left_mem_Icc.mpr hi) _ (right_mem_Icc.mpr hi)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi)] at hp'
      exact (dist_triangle _ (bcfSteepChart θ (a i.castSucc)) _).trans (by
        push_cast at hp'
        linarith only [ih, hp'])
  rw [Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
  simpa only [h₁, NNReal.coe_ofNat] using htel (Fin.last (n + 1))

end KPZErgodicity.GridTail
