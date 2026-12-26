module

public import PathLaws.Polymer.OCY.QWhittakerLimitDefs
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

private theorem qWhittakerP_mul (N : ℕ) (q : QParameter) (lam : QPartition N)
    (c : ℂ) (z : Fin (N + 1) → ℂ) :
    qWhittakerP N q lam (fun j => c * z j) =
      c ^ (∑ j, lam.1 j) * qWhittakerP N q lam z := by
  classical
  unfold qWhittakerP
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let entry (k : Fin (N + 1)) (i : Fin (k.val + 1)) : ℕ :=
    if h : k.val < N then (a ⟨⟨k.val, h⟩, i⟩).val else lam.1 ⟨i.val, by omega⟩
  let row (k : Fin (N + 1)) := ∑ i : Fin (k.val + 1), entry k i
  let prev (k : Fin (N + 1)) := ∑ i : Fin k.val, entry ⟨k.val - 1, by omega⟩
    ⟨i.val, by change i.val < k.val - 1 + 1; omega⟩
  have hi := (Finset.mem_filter.mp ha).2
  change ∀ (k : Fin N) (i : Fin (k.val + 1)),
    entry k.castSucc i ≤ entry k.succ i.castSucc ∧
      entry k.succ i.succ ≤ entry k.castSucc i at hi
  have hprev (k : Fin N) : prev k.succ = row k.castSucc := by
    simp [prev, row, Fin.val_succ, Fin.val_castSucc]
    rfl
  have hrow (k : Fin N) : prev k.succ ≤ row k.succ := by
    rw [hprev, show row k.succ = (∑ i : Fin (k.val + 1), entry k.succ i.castSucc) +
      entry k.succ (Fin.last (k.val + 1)) from Fin.sum_univ_castSucc _]
    exact (Finset.sum_le_sum fun i _ => (hi k i).1).trans (Nat.le_add_right _ _)
  have hzero : prev 0 = 0 := by simp [prev]
  -- Interlacing makes the row differences nonnegative, so their sum telescopes.
  have hdegree : (∑ k, (row k - prev k)) = ∑ j, lam.1 j := by
    rw [Finset.sum_tsub_distrib _ (fun k _ => Fin.cases (by simp [hzero]) hrow k),
      Fin.sum_univ_succ prev, Fin.sum_univ_castSucc row, hzero, zero_add]
    simp only [hprev, Nat.add_sub_cancel_left]
    simp [row, entry, Fin.val_last]
  change (∏ k, (c * z k) ^ (row k - prev k)) * _ =
    c ^ (∑ j, lam.1 j) * ((∏ k, z k ^ (row k - prev k)) * _)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree, mul_assoc]

local notation "Θ" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem integral_addCircle_pi (N : ℕ) (f : (Fin (N + 1) → Θ) → ℂ)
    (hf : Measurable f) :
    (∫ θ in qPlancherelTorus N, f (fun j => (θ j : Θ))) = ∫ θ, f θ := by
  -- Replace each closed interval by an almost-everywhere equal fundamental domain.
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h (i : Fin (N + 1)) : MeasurePreserving (fun x : ℝ => (x : Θ))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) volume := by
    simpa only [hπ] using AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hp := measurePreserving_pi
    (fun _ : Fin (N + 1) => (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi))
    (fun _ => (volume : Measure Θ)) h
  have hμ : (volume : Measure (Fin (N + 1) → ℝ)).restrict (qPlancherelTorus N) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) := by
    rw [qPlancherelTorus, volume_pi, ← Measure.restrict_congr_set
      (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin (N + 1) => (volume : Measure ℝ)))]
    exact Measure.restrict_pi_pi (fun _ : Fin (N + 1) => (volume : Measure ℝ)) _
  -- The product quotient map transfers the box integral to Haar measure.
  rw [hμ, ← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq, ← volume_pi]

private def qCirclePhase (x : Θ) : ℂ := AddCircle.toCircle x

private theorem qCirclePhase_coe (t : ℝ) : qCirclePhase (t : Θ) =
    Complex.exp (Complex.I * (t : ℂ)) := by
  rw [qCirclePhase, AddCircle.toCircle_apply_mk, div_self (Real.two_pi_pos.ne'),
    one_mul, Circle.coe_exp, mul_comm]

private theorem norm_qCirclePhase (x : Θ) : ‖qCirclePhase x‖ = 1 := Circle.norm_coe _

private theorem continuous_qCirclePhase : Continuous qCirclePhase :=
  continuous_induced_dom.comp AddCircle.continuous_toCircle

private theorem qCirclePhase_add (s t : Θ) :
    qCirclePhase (s + t) = qCirclePhase t * qCirclePhase s := by
  simp only [qCirclePhase, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]

private def qCircleWeight (N : ℕ) (q : QParameter) (lam : QPartition N)
    (θ : Fin (N + 1) → Θ) : ℂ :=
  let z := fun j => qCirclePhase (θ j)
  star (qWhittakerP N q lam z) *
    (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, qPochhammerInf q (z j / z k)) /
    ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))

private theorem continuous_qWhittakerP_circle (N : ℕ) (q : QParameter) (lam : QPartition N) :
    Continuous (fun θ : Fin (N + 1) → Θ => qWhittakerP N q lam (fun j => qCirclePhase (θ j))) := by
  have hz (j : Fin (N + 1)) : Continuous (fun θ : Fin (N + 1) → Θ => qCirclePhase (θ j)) :=
    continuous_qCirclePhase.comp (continuous_apply j)
  unfold qWhittakerP
  dsimp only
  fun_prop

private theorem continuous_qCircleWeight (N : ℕ) (q : QParameter) (lam : QPartition N) :
    Continuous (qCircleWeight N q lam) := by
  let z := fun (θ : Fin (N + 1) → Θ) j => qCirclePhase (θ j)
  have hz (j : Fin (N + 1)) : Continuous fun θ => z θ j :=
    continuous_qCirclePhase.comp (continuous_apply j)
  refine ((continuous_qWhittakerP_circle N q lam).star.mul (continuous_finsetProd _ fun j _ =>
    continuous_finsetProd _ fun k _ => (continuous_qPochhammerInf q).comp ?_)).div_const _
  refine (hz j).div (hz k) fun θ h => ?_
  have hn := norm_qCirclePhase (θ k)
  rw [show qCirclePhase (θ k) = 0 from h, norm_zero] at hn
  exact zero_ne_one hn

private theorem integral_qCircleWeight_eq_zero (N : ℕ) (q : QParameter) (lam : QPartition N)
    (m : ℕ) (hm : m ≠ ∑ j, lam.1 j) (g : (Fin (N + 1) → Θ) → ℂ)
    (hg : ∀ (t : Θ) θ, g (θ + fun _ => t) = qCirclePhase t ^ m * g θ) :
    (∫ θ, g θ * qCircleWeight N q lam θ) = 0 := by
  let d := ∑ j, lam.1 j
  let t := Real.pi / ((m : ℝ) - (d : ℝ))
  let c := qCirclePhase (t : Θ)
  let f := fun θ => g θ * qCircleWeight N q lam θ
  have hc : c ≠ 0 := by simp [c, qCirclePhase_coe]
  -- This angle makes the difference of the two degrees contribute a sign.
  have hsign : c ^ m * star (c ^ d) = -1 := by
    have hn : (m : ℂ) - (d : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm)
    simp only [c, qCirclePhase_coe, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_natCast, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast [t]
    field_simp [hn]
    ring
  -- Diagonal rotation preserves both the torus measure and every weight ratio.
  have hrotate (θ : Fin (N + 1) → Θ) : f (θ + fun _ => (t : Θ)) = -f θ := by
    have hz (j : Fin (N + 1)) :
        qCirclePhase ((θ + (fun _ : Fin (N + 1) => (t : Θ))) j) = c * qCirclePhase (θ j) := by
      exact qCirclePhase_add _ _
    have hratio (j k : Fin (N + 1)) :
        (c * qCirclePhase (θ j)) / (c * qCirclePhase (θ k)) =
          qCirclePhase (θ j) / qCirclePhase (θ k) :=
      mul_div_mul_left _ _ hc
    calc
      _ = (c ^ m * star (c ^ d)) * f θ := by
        dsimp only [f, qCircleWeight, d]
        simp only [hg, hz, qWhittakerP_mul, hratio, star_mul']
        ring
      _ = _ := by rw [hsign, neg_one_mul]
  have h := integral_add_right_eq_self (μ := (volume : Measure (Fin (N + 1) → Θ)))
    f (fun _ => (t : Θ))
  simp only [hrotate, integral_neg] at h
  change (∫ θ, f θ) = 0
  linear_combination -h / 2

/-- Degree selection is an omitted step in the torus projection: homogeneity from
Borodin–Corwin (135) and the exponential kernel in `PIeqn` leave only the term
whose degree is the size of the partition. The diagonal rotation proof of this
selection is supplied here. -/
theorem integral_qPlancherel_eq_degree (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) :
    let d := ∑ j, lam.1 j
    let f := fun (θ : Fin (N + 1) → ℝ) =>
      let z := fun j => Complex.exp (Complex.I * (θ j : ℂ))
      (∑ j, z j) ^ d * (star (qWhittakerP N q lam z) *
        (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, qPochhammerInf q (z j / z k)) /
        ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ)))
    IntegrableOn f (qPlancherelTorus N) ∧
      IntegrableOn (qPlancherelIntegrand N q γ lam) (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) =
        ((γ.1 : ℂ) ^ d / (d.factorial : ℂ)) * (∫ θ in qPlancherelTorus N, f θ) := by
  dsimp only
  let d := ∑ j, lam.1 j
  let S := fun θ : Fin (N + 1) → Θ => ∑ j, qCirclePhase (θ j)
  let W := qCircleWeight N q lam
  let G := fun θ : Fin (N + 1) → Θ => S θ ^ d * W θ
  let F := fun m (θ : Fin (N + 1) → Θ) => ((γ.1 : ℂ) * S θ) ^ m / (m.factorial : ℂ) * W θ
  have hS : Continuous S := continuous_finsetSum _ fun j _ =>
    continuous_qCirclePhase.comp (continuous_apply j)
  have hW := continuous_qCircleWeight N q lam
  have hG : Continuous G := (hS.pow _).mul hW
  have hcont : Continuous (fun θ : Fin (N + 1) → ℝ => G (fun j => (θ j : Θ))) :=
    hG.comp (continuous_pi fun j => (AddCircle.continuous_mk' _).comp (continuous_apply j))
  simp only [G, S, W, qCircleWeight, qCirclePhase_coe] at hcont
  refine ⟨hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc),
    integrable_qPlancherel N q γ lam, ?_⟩
  -- Integrate the absolutely convergent exponential series under a common majorant.
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hW.norm.continuousOn
  have hw (θ) : ‖W θ‖ ≤ C := hC (mem_image_of_mem _ (mem_univ θ))
  let B := fun m : ℕ => (γ.1 * (N + 1)) ^ m / (m.factorial : ℝ) * C
  have hB : Summable B :=
    (NormedSpace.expSeries_div_hasSum_exp (γ.1 * (N + 1))).summable.mul_right C
  -- Each phase has norm one, so the scalar exponential series dominates uniformly.
  have hn (m) (θ) : ‖F m θ‖ ≤ B m := by
    have hS_bound : ‖S θ‖ ≤ N + 1 := by
      simpa only [S, norm_qCirclePhase, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_succ] using norm_sum_le Finset.univ
          (fun j : Fin (N + 1) => qCirclePhase (θ j))
    simp only [F, B, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos γ.2]
    gcongr
    · exact div_nonneg (pow_nonneg (mul_nonneg γ.2.le (by positivity)) _) (Nat.cast_nonneg _)
    · exact mul_nonneg γ.2.le (norm_nonneg _)
    · exact γ.2.le
    · exact hw θ
  have hpoint (θ : Fin (N + 1) → Θ) :
      HasSum (fun m => F m θ) (Complex.exp ((γ.1 : ℂ) * S θ) * W θ) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((γ.1 : ℂ) * S θ)).mul_right (W θ)
  have hF (m) : Continuous (F m) :=
    (((continuous_const.mul hS).pow m).div_const _).mul hW
  have hsum := hasSum_integral_of_dominated_convergence
    (μ := (volume : Measure (Fin (N + 1) → Θ))) (fun m _ => B m)
    (fun m => (hF m).aestronglyMeasurable) (fun m => ae_of_all _ (hn m))
    (ae_of_all _ fun _ => hB) (integrable_const _) (ae_of_all _ hpoint)
  -- All degrees other than the partition size vanish by diagonal rotation.
  have hterm (m : ℕ) : (∫ θ, F m θ) =
      if m = d then ((γ.1 : ℂ) ^ d / (d.factorial : ℂ)) * (∫ θ, G θ) else 0 := by
    have hF_eq : F m = fun θ => ((γ.1 : ℂ) ^ m / (m.factorial : ℂ)) *
        (S θ ^ m * W θ) := by
      ext θ
      simp only [F, mul_pow]
      ring
    rw [hF_eq, integral_const_mul]
    split_ifs with hm
    · subst m
      rfl
    · rw [integral_qCircleWeight_eq_zero N q lam m hm (fun θ => S θ ^ m), mul_zero]
      intro t θ
      simp only [S, Pi.add_apply, qCirclePhase_add, ← Finset.mul_sum, mul_pow]
  simp_rw [hterm] at hsum
  have hresult := hsum.tsum_eq.symm.trans (tsum_ite_eq d
    (fun _ : ℕ => ((γ.1 : ℂ) ^ d / (d.factorial : ℂ)) * (∫ θ, G θ)))
  -- Transfer both remaining Haar integrals back to the angle box.
  have hpull := integral_addCircle_pi N (fun θ =>
    Complex.exp ((γ.1 : ℂ) * S θ) * W θ) (((continuous_const.mul hS).cexp.mul hW).measurable)
  rw [← hpull, ← integral_addCircle_pi N G hG.measurable] at hresult
  simpa only [qPlancherelIntegrand, G, S, W, qCircleWeight, qCirclePhase_coe, mul_div_assoc,
    mul_assoc] using hresult

end
end KPZErgodicity.GridTail
