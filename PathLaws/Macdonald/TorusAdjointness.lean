module

public import PathLaws.Macdonald.DifferenceTriangularAux
public import PathLaws.Macdonald.TorusPreliminaries
public import PathLaws.Polymer.OCY.OcyLaplaceTransformAux
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

open KPZErgodicity.GridTail MeasureTheory MvPolynomial
open scoped BigOperators Classical Real

noncomputable section

namespace PathLaws.Macdonald

namespace TorusAdjointness

local notation "Θ" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
section Annulus

open Filter Real Set

local notation "ν" => AddCircle.haarAddCircle (T := 2 * π)
local notation "torusMeasure(" n ")" => Measure.pi (fun _ : Fin (n + 1) => ν)
local notation "circlePoint" => (fun η : Θ => (AddCircle.toCircle η : ℂ))

/-- At period (2π), the circle coordinate in Borodin–Corwin `torusSec` agrees
with the coordinate on the additive circle used by the Haar transfer. -/
private theorem circlePoint_coe (x : ℝ) :
    circlePoint (x : Θ) = Complex.exp (Complex.I * (x : ℂ)) := by
  change (AddCircle.toCircle (x : Θ) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, mul_comm]

private theorem integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℂ}
    (hf : Continuous f) : Integrable f m := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

private theorem circleAverage_eq_haar (f : ℂ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.sphere 0 R)) :
    CircleIntegrable f 0 R ∧ Integrable (fun η : Θ => f ((R : ℂ) * circlePoint η)) ν ∧
      circleAverage f 0 R = ∫ η : Θ, f ((R : ℂ) * circlePoint η) ∂ν := by
  have harg : Continuous (fun η : Θ => (R : ℂ) * circlePoint η) :=
    continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have hmapped : MapsTo (fun η : Θ => (R : ℂ) * circlePoint η) univ (Metric.sphere 0 R) := by
    intro η _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
      (AddCircle.toCircle η).norm_coe]
  refine ⟨hf.circleIntegrable hR, integrable_of_continuous
    (continuousOn_univ.mp (hf.comp harg.continuousOn hmapped)), ?_⟩
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp [circleAverage, circleMap, circlePoint_coe, mul_comm Complex.I]

private theorem continuousOn_sphere_of_annulus {f : ℂ → ℂ} {ρ R : ℝ}
    (hρ : 1 ≤ ρ) (hρR : ρ ≤ R)
    (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ R → DifferentiableAt ℂ f w) :
    ContinuousOn f (Metric.sphere 0 ρ) := by
  intro w hw
  simp only [Metric.mem_sphere, dist_zero_right] at hw
  exact (hf w (hw ▸ hρ) (hw ▸ hρR)).continuousAt.continuousWithinAt

private theorem average_eq_of_annulus {f : ℂ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ R → DifferentiableAt ℂ f w) :
    CircleIntegrable f 0 1 ∧ CircleIntegrable f 0 R ∧
      circleAverage f 0 1 = circleAverage f 0 R := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨(continuousOn_sphere_of_annulus le_rfl hR hf).circleIntegrable zero_le_one,
    (continuousOn_sphere_of_annulus hR le_rfl hf).circleIntegrable hp.le, ?_⟩
  rw [circleAverage_eq_circleIntegral one_ne_zero, circleAverage_eq_circleIntegral hp.ne']
  apply congrArg (fun z : ℂ => ((2 * π * Complex.I : ℂ)⁻¹) • z)
  symm
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    zero_lt_one hR countable_empty
  · intro w hw
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hw
    exact (hf w hw.2 hw.1).continuousAt.continuousWithinAt
  · intro w hw
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_le] at hw
    exact hf w hw.1.2.le hw.1.1.le

/-- The change of radius in the direct Lean derivation of adjointness.
The derivation uses the pairing formula in Borodin–Corwin `torusSec` and
the subset-shift formula preceding `prop5`. After cancellation of the cross
factors, averaging rotations moves the selected coordinates together
across the annulus of holomorphy. -/
private theorem integral_eq_of_annulus {n : ℕ} (I : Finset (Fin (n + 1))) {R : ℝ} (hR : 1 ≤ R)
    (F : (Fin (n + 1) → Θ) → ℂ → ℂ)
    (hd : ∀ θ w, 1 ≤ ‖w‖ → ‖w‖ ≤ R → DifferentiableAt ℂ (F θ) w)
    (hc : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R → Continuous fun θ => F θ (ρ : ℂ))
    (hrot : ∀ (θ : Fin (n + 1) → Θ) (η : Θ) (ρ : ℝ),
      F θ ((ρ : ℂ) * circlePoint η) =
        F (θ + fun i => if i ∈ I then η else 0) (ρ : ℂ)) :
    Integrable (fun θ => F θ 1) (torusMeasure(n)) ∧ Integrable (fun θ => F θ (R : ℂ)) (torusMeasure(n)) ∧
      (∫ θ, F θ 1 ∂torusMeasure(n)) = ∫ θ, F θ (R : ℂ) ∂torusMeasure(n) := by
  -- Averaging rotations leaves either torus integral unchanged by Haar invariance.
  have haverage (ρ : ℝ) (hρ : 1 ≤ ρ) (hρR : ρ ≤ R) :
      Integrable (fun θ => F θ (ρ : ℂ)) (torusMeasure(n)) ∧
      Integrable (fun θ => circleAverage (F θ) 0 ρ) (torusMeasure(n)) ∧
        (∫ θ, F θ (ρ : ℂ) ∂torusMeasure(n)) =
          ∫ θ, circleAverage (F θ) 0 ρ ∂torusMeasure(n) := by
    let H := fun p : (Fin (n + 1) → Θ) × Θ => F p.1 ((ρ : ℂ) * circlePoint p.2)
    have hH : Continuous H := by
      have harg : Continuous (fun p : (Fin (n + 1) → Θ) × Θ =>
          p.1 + fun i => if i ∈ I then p.2 else 0) := by
        apply continuous_fst.add
        exact continuous_pi fun i => by
          by_cases hi : i ∈ I
          · simpa only [ite_eq_left hi] using
              (continuous_snd : Continuous (Prod.snd : (Fin (n + 1) → Θ) × Θ → Θ))
          · simp only [ite_eq_right hi]
            exact continuous_const
      exact ((hc ρ hρ hρR).comp harg).congr fun p => (hrot p.1 p.2 ρ).symm
    have hHi : Integrable H ((torusMeasure(n)).prod ν) := integrable_of_continuous hH
    have hcircle (θ : Fin (n + 1) → Θ) :
        circleAverage (F θ) 0 ρ = ∫ η, H (θ, η) ∂ν :=
      (circleAverage_eq_haar (F θ) (zero_le_one.trans hρ)
        (continuousOn_sphere_of_annulus hρ hρR (hd θ))).2.2
    simp only [hcircle]
    refine ⟨integrable_of_continuous (hc ρ hρ hρR), hHi.integral_prod_left, ?_⟩
    change (∫ θ, F θ (ρ : ℂ) ∂torusMeasure(n)) = ∫ θ, ∫ η, H (θ, η) ∂ν ∂torusMeasure(n)
    rw [integral_integral_swap hHi]
    have heq (η : Θ) : (∫ θ, H (θ, η) ∂torusMeasure(n)) = ∫ θ, F θ (ρ : ℂ) ∂torusMeasure(n) := by
      simp only [H, hrot]
      exact integral_add_right_eq_self (μ := torusMeasure(n)) (fun θ => F θ (ρ : ℂ)) _
    simp_rw [heq]
    simp
  have h₁ := haverage 1 le_rfl hR
  rw [Complex.ofReal_one] at h₁
  have h₂ := haverage R hR le_rfl
  refine ⟨h₁.1, h₂.1, ?_⟩
  -- The canceled integrand has equal averages at the two radii.
  rw [h₁.2.2, h₂.2.2]
  exact integral_congr_ae (.of_forall fun θ => (average_eq_of_annulus hR (hd θ)).2.2)

end Annulus

variable {n : ℕ}

local notation "V" => Fin (n + 1)
local notation "P" => MvPolynomial V ℂ
local notation "torusMeasure" => Measure.pi (fun _ : V => AddCircle.haarAddCircle (T := 2 * Real.pi))

private def point (θ : V → Θ) (i : V) : ℂ := AddCircle.toCircle (θ i)

private lemma continuous_point : Continuous (point (n := n)) := by
  apply continuous_pi
  intro i
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp (continuous_apply i)

private lemma norm_point (θ : V → Θ) (i : V) : ‖point θ i‖ = 1 :=
  (AddCircle.toCircle (θ i)).norm_coe

private def scale (w : ℂ) (I : Finset V) (z : V → ℂ) (i : V) : ℂ :=
  (if i ∈ I then w else 1) * z i

private lemma scale_one (I : Finset V) (z : V → ℂ) : scale 1 I z = z := by
  funext i
  simp [scale]

private lemma scale_mul (u w : ℂ) (I : Finset V) (z : V → ℂ) :
    scale (u * w) I z = scale u I (scale w I z) := by
  funext i
  by_cases hi : i ∈ I <;> simp [scale, hi, mul_assoc]

private lemma scale_ne_zero {w : ℂ} (hw : w ≠ 0) (I : Finset V) {z : V → ℂ}
    (hz : ∀ i, z i ≠ 0) (i : V) : scale w I z i ≠ 0 := by
  by_cases hi : i ∈ I <;> simp [scale, hi, hw, hz i]

private def ratioWeight (q : QParameter) (t : TParameter) (x : ℂ) : ℂ :=
  qPochhammerInf q x / qPochhammerInf q ((t.1 : ℂ) * x)

private def crossArg (q : QParameter) (I : Finset V) (z : V → ℂ) (i j : V) : ℂ :=
  (if i ∈ I ∧ j ∉ I then (q.1 : ℂ) else 1) * (z i / z j)

private def subsetWeight (q : QParameter) (t : TParameter) (I : Finset V) (z : V → ℂ) : ℂ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ratioWeight q t (crossArg q I z i j)

private lemma q_norm (q : QParameter) : ‖(q.1 : ℂ)‖ = q.1 := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]

private lemma denominator_ne_zero (q : QParameter) (t : TParameter) {x : ℂ}
    (hx : ‖x‖ ≤ 1) : qPochhammerInf q ((t.1 : ℂ) * x) ≠ 0 := by
  apply PathLaws.Macdonald.qPochhammerInf_ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_right t.2.1 hx).trans_lt t.2.2

private lemma pochhammer_step (q : QParameter) (x : ℂ) :
    (1 - x) * qPochhammerInf q ((q.1 : ℂ) * x) = qPochhammerInf q x := by
  simpa [qPochhammer, mul_comm x (q.1 : ℂ)] using qPochhammer_mul_tail_arg q x 1

private lemma ratioWeight_one (q : QParameter) (t : TParameter) :
    ratioWeight q t 1 = 0 := by
  have h := pochhammer_step q 1
  simp only [sub_self, zero_mul] at h
  simp [ratioWeight, ← h]

private lemma cancel_ratioWeight (q : QParameter) (t : TParameter) {a b : ℂ}
    (hb : b ≠ 0) (hab : ‖a / b‖ ≤ 1) :
    (a - b) * ratioWeight q t ((q.1 : ℂ) * (a / b)) =
      ((t.1 : ℂ) * a - b) * ratioWeight q t (a / b) := by
  let x := a / b
  have hqx : ‖(q.1 : ℂ) * x‖ ≤ 1 := by
    rw [norm_mul, q_norm]
    exact (mul_le_of_le_one_right q.2.1.le hab).trans q.2.2.le
  have ht := pochhammer_step q ((t.1 : ℂ) * x)
  have hcomm : (q.1 : ℂ) * ((t.1 : ℂ) * x) = (t.1 : ℂ) * ((q.1 : ℂ) * x) :=
    mul_left_comm _ _ _
  -- The first factor in each infinite product supplies the cross ratio.
  rw [hcomm] at ht
  change (a - b) * ratioWeight q t ((q.1 : ℂ) * x) =
    ((t.1 : ℂ) * a - b) * ratioWeight q t x
  unfold ratioWeight
  simp only [← mul_div_assoc]
  have hx : ‖x‖ ≤ 1 := hab
  apply (div_eq_div_iff (denominator_ne_zero q t hqx) (denominator_ne_zero q t hx)).mpr
  rw [← ht, ← pochhammer_step q x]
  have ha : a = b * x := by simp [x, hb, mul_comm b]
  rw [ha]
  ring

private lemma eval_shift (q : QParameter) (I : Finset V) (z : V → ℂ) (f : P) :
    eval z (DifferenceTriangular.shift (q.1 : ℂ) I f) = eval (scale (q.1 : ℂ) I z) f := by
  unfold DifferenceTriangular.shift
  change eval₂Hom (RingHom.id ℂ) z (bind₁ _ f) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun v : V → ℂ => eval v f)
  funext i
  change eval z ((if i ∈ I then C (q.1 : ℂ) else 1) * X i) = _
  by_cases hi : i ∈ I <;> simp [scale, hi]

private lemma subsetWeight_eq_zero_of_eq (q : QParameter) (t : TParameter) (I : Finset V)
    {z : V → ℂ} (hz : ∀ i, z i ≠ 0) {i j : V} (hij : i ≠ j) (heq : z i = z j) :
    subsetWeight q t I z = 0 := by
  have hzero (a b : V) (hab : a ≠ b) (h : z a = z b) (hc : ¬ (a ∈ I ∧ b ∉ I)) :
      subsetWeight q t I z = 0 := by
    unfold subsetWeight
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) ?_
    simp [crossArg, hc, h, hz b, ratioWeight_one]
  by_cases hc : i ∈ I ∧ j ∉ I
  · exact hzero j i hij.symm heq.symm (fun h => h.2 hc.1)
  · exact hzero i j hij heq hc

private lemma eval_quotient_mul_weight (q : QParameter) (t : TParameter) (r : ℕ)
    {f F : P} (hF : macdonaldDifferenceNumerator n q t r f = macdonaldDifferenceDenominator n * F)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    eval z F * subsetWeight q t ∅ z =
      ∑ I ∈ Finset.univ.powersetCard r, eval (scale (q.1 : ℂ) I z) f * subsetWeight q t I z := by
  have hn (i : V) : z i ≠ 0 := by
    intro hi
    simpa [hi] using hz i
  by_cases hinj : Function.Injective z
  · let D := ∏ i, ∏ j ∈ Finset.univ.erase i, (z i - z j)
    have hD : D ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hinj h).symm
    have hDmul (I : Finset V) :
        D * subsetWeight q t I z =
          (∏ i, ∏ j ∈ Finset.univ.erase i, eval z (DifferenceTriangular.factor (t.1 : ℂ) I i j)) *
            subsetWeight q t ∅ z := by
      simp only [D, subsetWeight, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      have hnorm : ‖z i / z j‖ ≤ 1 := by simp [hz]
      by_cases h : i ∈ I ∧ j ∉ I
      · simpa [crossArg, DifferenceTriangular.factor, h] using cancel_ratioWeight q t (hn j) hnorm
      · simp [crossArg, DifferenceTriangular.factor, h]
    have heval := congrArg (fun p : P => eval z p) hF
    rw [DifferenceTriangular.numerator_eq] at heval
    simp only [map_sum, map_mul, map_prod, macdonaldDifferenceDenominator, map_sub, eval_X,
      eval_shift] at heval
    apply mul_left_cancel₀ hD
    rw [Finset.mul_sum]
    calc
      D * (eval z F * subsetWeight q t ∅ z) =
          (D * eval z F) * subsetWeight q t ∅ z := by ring
      _ = ∑ I ∈ Finset.univ.powersetCard r,
          D * (eval (scale (q.1 : ℂ) I z) f * subsetWeight q t I z) := by
        rw [← show _ = D * eval z F from heval, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro I _
        rw [← mul_left_comm (eval (scale (q.1 : ℂ) I z) f), hDmul I]
        ring
  · obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hinj
    -- One orientation of a coincident pair retains the vanishing factor.
    simp [subsetWeight_eq_zero_of_eq q t _ hn hij h]

private lemma star_weight (q : QParameter) (t : TParameter) (I : Finset V)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    star (subsetWeight q t I z) = subsetWeight q t Iᶜ z := by
  classical
  have hstar (i j : V) : star (crossArg q I z i j) = crossArg q Iᶜ z j i := by
    have hi' := (Complex.inv_eq_conj (hz i)).symm
    have hj' := (Complex.inv_eq_conj (hz j)).symm
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [crossArg, hi, hj, hi', hj', div_eq_mul_inv, mul_comm]
  have hprod (K : Finset V) :
      subsetWeight q t K z = ∏ i : V, ∏ j : V,
        if j ≠ i then ratioWeight q t (crossArg q K z i j) else 1 := by
    simp only [subsetWeight, ← Finset.prod_filter, Finset.filter_ne']
  -- Conjugation inverts each circle ratio. Transpose the ordered pairs.
  rw [hprod I, hprod Iᶜ, ← Finset.prod_comm]
  change (starRingEnd ℂ) _ = _
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · have hratio : star (ratioWeight q t (crossArg q I z j i)) =
        ratioWeight q t (crossArg q Iᶜ z i j) := by
      simp [ratioWeight, star_div₀, star_qPochhammerInf, hstar]
    change (starRingEnd ℂ) _ = _ at hratio
    simpa [h, Ne.symm h] using hratio

private lemma star_empty_weight (q : QParameter) (t : TParameter) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) :
    star (subsetWeight q t ∅ z) = subsetWeight q t ∅ z := by
  rw [star_weight q t ∅ hz]
  simp [subsetWeight, crossArg]

private lemma crossArg_scale (q : QParameter) (I : Finset V) {z : V → ℂ}
    {w : ℂ} (hw : w ≠ 0) (i j : V) :
    crossArg q I (scale w I z) i j =
      if i ∈ I then
        if j ∈ I then z i / z j else (q.1 : ℂ) * w * (z i / z j)
      else if j ∈ I then (z i / z j) / w else z i / z j := by
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simpa [crossArg, scale, hi, hj] using mul_div_mul_left (z i) (z j) hw
  · simp [crossArg, scale, hi, hj, mul_div_assoc, mul_assoc]
  · simp [crossArg, scale, hi, hj, div_div, mul_comm w (z j)]
  · simp [crossArg, scale, hi, hj]

private lemma norm_crossArg_scale (q : QParameter) (I : Finset V) {z : V → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ ≤ q.1⁻¹) (i j : V) :
    ‖crossArg q I (scale w I z) i j‖ ≤ 1 := by
  have hw : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h₁)
  have hq : q.1 * ‖w‖ ≤ 1 := by
    simpa [q.2.1.ne'] using mul_le_mul_of_nonneg_left h₂ q.2.1.le
  -- After dilation the outward ratios carry q and the inward ratios carry w⁻¹.
  rw [crossArg_scale q I hw]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [hi, hj, hz, abs_of_pos q.2.1, hq, inv_le_one_of_one_le₀ h₁]

private lemma crossArg_outer (q : QParameter) (I : Finset V) (z : V → ℂ) (i j : V) :
    crossArg q I (scale (q.1 : ℂ)⁻¹ I z) i j = crossArg q Iᶜ z i j := by
  have hq : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.2.1.ne'
  rw [crossArg_scale q I (inv_ne_zero hq)]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [crossArg, hi, hj, hq, div_eq_mul_inv, mul_comm]

private lemma star_eval_scaled {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (q : ℝ) (I : Finset V) (g : P) :
    eval (fun i => (scale (q : ℂ)⁻¹ I z i)⁻¹) (MvPolynomial.map (starRingEnd ℂ) g) =
      star (eval (scale (q : ℂ) I z) g) := by
  rw [show star (eval (scale (q : ℂ) I z) g) =
      (starRingEnd ℂ) (eval (scale (q : ℂ) I z) g) from rfl, MvPolynomial.map_eval]
  apply congrArg (fun v : V → ℂ => eval v (MvPolynomial.map (starRingEnd ℂ) g))
  funext i
  have h := (Complex.inv_eq_conj (hz i)).symm
  by_cases hi : i ∈ I <;> simp [scale, hi, h, mul_comm]

private lemma differentiableAt_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {z : X → V → ℂ} (hz : ∀ i, DifferentiableAt ℂ (fun u => z u i) x) (f : P) :
    DifferentiableAt ℂ (fun u => eval (z u) f) x := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using differentiableAt_const a
  | add p s hp hs => simpa only [map_add] using hp.fun_add hs
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.fun_mul (hz i)

private lemma continuous_subsetWeight (q : QParameter) (t : TParameter) (I : Finset V)
    {X : Type*} [TopologicalSpace X] {z : X → V → ℂ} (hz : Continuous z)
    (hn : ∀ x i, z x i ≠ 0) (ha : ∀ x i j, ‖crossArg q I (z x) i j‖ ≤ 1) :
    Continuous (fun x => subsetWeight q t I (z x)) := by
  unfold subsetWeight
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  have hc : Continuous fun x => crossArg q I (z x) i j :=
    continuous_const.mul (((continuous_apply i).comp hz).div
      ((continuous_apply j).comp hz) fun x => hn x j)
  exact ((continuous_qPochhammerInf q).comp hc).div
    ((continuous_qPochhammerInf q).comp (continuous_const.mul hc))
    (fun x => denominator_ne_zero q t (ha x i j))

private lemma continuous_scale {X : Type*} [TopologicalSpace X] {z : X → V → ℂ}
    (hz : Continuous z) (w : ℂ) (I : Finset V) :
    Continuous (fun x => scale w I (z x)) :=
  continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hz)

private lemma continuous_weight_on_circle (q : QParameter) (t : TParameter) (I : Finset V) :
    Continuous (fun θ : V → Θ => subsetWeight q t I (point θ)) := by
  refine continuous_subsetWeight q t I continuous_point
    (fun θ i => norm_pos_iff.mp (by rw [norm_point]; exact zero_lt_one)) ?_
  intro θ i j
  by_cases h : i ∈ I ∧ j ∉ I <;>
    simp [crossArg, h, norm_point, abs_of_pos q.2.1, q.2.2.le]

private def contourIntegrand (q : QParameter) (t : TParameter) (I : Finset V)
    (f g : P) (θ : V → Θ) (w : ℂ) : ℂ :=
  let z := scale w I (point θ)
  eval (scale (q.1 : ℂ) I z) f *
    eval (fun i => (z i)⁻¹) (MvPolynomial.map (starRingEnd ℂ) g) * subsetWeight q t I z

private lemma contour_holomorphic (q : QParameter) (t : TParameter) (I : Finset V)
    (f g : P) (θ : V → Θ) (w : ℂ) (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ ≤ q.1⁻¹) :
    DifferentiableAt ℂ (contourIntegrand q t I f g θ) w := by
  let z := fun v : ℂ => scale v I (point θ)
  have hw := norm_pos_iff.mp (zero_lt_one.trans_le h₁)
  have hn : ∀ i, z w i ≠ 0 :=
    scale_ne_zero hw I fun i => norm_pos_iff.mp (by rw [norm_point]; exact zero_lt_one)
  have hz (i : V) : DifferentiableAt ℂ (fun v => z v i) w := by
    by_cases hi : i ∈ I <;> simp only [z, scale, hi, ite_true, ite_false] <;> fun_prop
  apply DifferentiableAt.mul
  · exact (differentiableAt_eval (fun i => (hz i).const_mul _) f).mul
      (differentiableAt_eval (fun i => (hz i).inv (hn i)) _)
  · apply DifferentiableAt.fun_finsetProd
    intro i _
    apply DifferentiableAt.fun_finsetProd
    intro j _
    have hc : DifferentiableAt ℂ (fun v => crossArg q I (z v) i j) w :=
      ((hz i).div (hz j) (hn j)).const_mul _
    exact ((KPZErgodicity.GridTail.differentiable_qPochhammerInf q _).comp w hc).div
      ((KPZErgodicity.GridTail.differentiable_qPochhammerInf q _).comp w (hc.const_mul _))
      (denominator_ne_zero q t (norm_crossArg_scale q I (norm_point θ) h₁ h₂ i j))

private lemma contour_continuous (q : QParameter) (t : TParameter) (I : Finset V)
    (f g : P) (ρ : ℝ) (h₁ : 1 ≤ ρ) (h₂ : ρ ≤ q.1⁻¹) :
    Continuous (fun θ => contourIntegrand q t I f g θ (ρ : ℂ)) := by
  have hp : 0 < ρ := zero_lt_one.trans_le h₁
  have hn : ‖(ρ : ℂ)‖ = ρ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hne (θ : V → Θ) (i : V) : scale (ρ : ℂ) I (point θ) i ≠ 0 :=
    scale_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') I
      (fun k => norm_pos_iff.mp (by rw [norm_point]; exact zero_lt_one)) i
  have hc := continuous_scale continuous_point (ρ : ℂ) I
  have hweight := continuous_subsetWeight q t I hc hne fun θ i j =>
    norm_crossArg_scale q I (norm_point θ) (by rwa [hn]) (by rwa [hn]) i j
  exact ((f.continuous_eval.comp (continuous_scale hc (q.1 : ℂ) I)).mul
    ((MvPolynomial.map (starRingEnd ℂ) g).continuous_eval.comp
      (continuous_pi fun i => ((continuous_apply i).comp hc).inv₀ (fun θ => hne θ i)))).mul hweight

private lemma contour_rotate (q : QParameter) (t : TParameter) (I : Finset V)
    (f g : P) (θ : V → Θ) (η : Θ) (ρ : ℝ) :
    contourIntegrand q t I f g θ ((ρ : ℂ) * (AddCircle.toCircle η : ℂ)) =
      contourIntegrand q t I f g (θ + fun i => if i ∈ I then η else 0) (ρ : ℂ) := by
  have hp : point (θ + fun i => if i ∈ I then η else 0) =
      scale (AddCircle.toCircle η : ℂ) I (point θ) := by
    funext i
    by_cases hi : i ∈ I <;> simp [point, scale, hi, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
  unfold contourIntegrand
  rw [scale_mul, hp]

private lemma integral_subset_pair (q : QParameter) (t : TParameter) (I : Finset V) (f g : P) :
    let L := fun θ : V → Θ => eval (scale (q.1 : ℂ) I (point θ)) f *
      star (eval (point θ) g) * subsetWeight q t I (point θ)
    let R := fun θ : V → Θ => eval (point θ) f *
      star (eval (scale (q.1 : ℂ) I (point θ)) g) * subsetWeight q t Iᶜ (point θ)
    Integrable L torusMeasure ∧ Integrable R torusMeasure ∧
      (∫ θ, L θ ∂torusMeasure) = ∫ θ, R θ ∂torusMeasure := by
  have hR : 1 ≤ q.1⁻¹ := (one_le_inv₀ q.2.1).mpr q.2.2.le
  have hq : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.2.1.ne'
  have h := integral_eq_of_annulus I hR (contourIntegrand q t I f g)
    (contour_holomorphic q t I f g) (contour_continuous q t I f g)
    (contour_rotate q t I f g)
  have hL (θ : V → Θ) :
      contourIntegrand q t I f g θ 1 =
        eval (scale (q.1 : ℂ) I (point θ)) f *
          star (eval (point θ) g) * subsetWeight q t I (point θ) := by
    have hg := star_eval_scaled (norm_point θ) 1 I g
    simp only [Complex.ofReal_one, inv_one, scale_one] at hg
    simp only [contourIntegrand, scale_one, hg]
  have hU (θ : V → Θ) :
      contourIntegrand q t I f g θ (↑(q.1⁻¹) : ℂ) =
        eval (point θ) f *
          star (eval (scale (q.1 : ℂ) I (point θ)) g) * subsetWeight q t Iᶜ (point θ) := by
    -- At the outer radius the shift cancels on f and moves to the inverse coordinates of g.
    simp only [contourIntegrand, Complex.ofReal_inv, ← scale_mul,
      mul_inv_cancel₀ hq, scale_one, star_eval_scaled (norm_point θ)]
    simp only [subsetWeight, crossArg_outer q I]
  simp only [hL, hU] at h
  exact h

private def haarPairIntegrand (q : QParameter) (t : TParameter) (f g : P) (θ : V → Θ) : ℂ :=
  eval (point θ) f * star (eval (point θ) g) * subsetWeight q t ∅ (point θ) /
    ((2 * (Real.pi : ℂ)) ^ (n + 1) * ((n + 1).factorial : ℂ))

private lemma continuous_pair (q : QParameter) (t : TParameter) (f g : P) :
    Continuous (haarPairIntegrand q t f g) :=
  (((f.continuous_eval.comp continuous_point).mul
    (g.continuous_eval.comp continuous_point).star).mul
    (continuous_weight_on_circle q t ∅)).div_const _

private lemma pair_coe (q : QParameter) (t : TParameter) (f g : P) (θ : V → ℝ) :
    haarPairIntegrand q t f g (fun j => (θ j : Θ)) =
      torusPairIntegrand n q t (fun z => eval z f) (fun z => eval z g) θ := by
  have hp : point (fun j => (θ j : Θ)) = torusPoint θ := funext fun i => circlePoint_coe (θ i)
  simp [haarPairIntegrand, hp, subsetWeight, crossArg, ratioWeight, torusPairIntegrand, macdonaldTorusWeight,
    mul_assoc]

private lemma integral_pair_eq (q : QParameter) (t : TParameter) (r : ℕ)
    {f F g G : P}
    (hF : macdonaldDifferenceNumerator n q t r f = macdonaldDifferenceDenominator n * F)
    (hG : macdonaldDifferenceNumerator n q t r g = macdonaldDifferenceDenominator n * G) :
    (∫ θ, haarPairIntegrand q t F g θ ∂torusMeasure) =
      ∫ θ, haarPairIntegrand q t f G θ ∂torusMeasure := by
  let S : Finset (Finset V) := Finset.univ.powersetCard r
  let L := fun (I : Finset V) (θ : V → Θ) => eval (scale (q.1 : ℂ) I (point θ)) f *
      star (eval (point θ) g) * subsetWeight q t I (point θ)
  let R := fun (I : Finset V) (θ : V → Θ) => eval (point θ) f *
      star (eval (scale (q.1 : ℂ) I (point θ)) g) * subsetWeight q t Iᶜ (point θ)
  let c := ((2 * (Real.pi : ℂ)) ^ (n + 1) * ((n + 1).factorial : ℂ))
  -- Expand the two cleared quotients against the weight, with collisions included.
  have hL (θ : V → Θ) : haarPairIntegrand q t F g θ = (∑ I ∈ S, L I θ) / c := by
    unfold haarPairIntegrand
    rw [mul_right_comm, eval_quotient_mul_weight q t r hF (norm_point θ), Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    dsimp [L]
    ring
  have hR (θ : V → Θ) : haarPairIntegrand q t f G θ = (∑ I ∈ S, R I θ) / c := by
    have h := congrArg (starRingEnd ℂ) (eval_quotient_mul_weight q t r hG (norm_point θ))
    simp only [map_sum, map_mul] at h
    change star (eval (point θ) G) * star (subsetWeight q t ∅ (point θ)) = _ at h
    rw [star_empty_weight q t (norm_point θ)] at h
    unfold haarPairIntegrand
    rw [mul_assoc, h, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    dsimp [R]
    have hstar : (starRingEnd ℂ) (subsetWeight q t I (point θ)) =
        subsetWeight q t Iᶜ (point θ) := star_weight q t I (norm_point θ)
    rw [hstar]
    ring
  -- The annulus calculation identifies the integrals term by term.
  have hI (I : Finset V) : Integrable (L I) torusMeasure ∧ Integrable (R I) torusMeasure ∧
      (∫ θ, L I θ ∂torusMeasure) = ∫ θ, R I θ ∂torusMeasure :=
    integral_subset_pair q t I f g
  simp_rw [hL, hR, integral_div, integral_finsetSum S (fun I _ => (hI I).1),
    integral_finsetSum S (fun I _ => (hI I).2.1), fun I => (hI I).2.2]

end TorusAdjointness

open TorusAdjointness

/-- The subset-shift operators defined before Borodin–Corwin `prop5` are
self-adjoint for the pairing defined in `torusSec`. The difference equations
use cleared denominators and omit the scalar prefactors on both sides.
Borodin–Corwin state torus orthogonality in `torusSec`, citing Macdonald VI (9.10)
for the pairing, and state the eigenrelation in `prop5`, citing VI (4.15).
The Lean proof derives adjointness directly from the pairing and shift formulas
by canceling the cross factors and changing radius on a pole-free annulus. -/
theorem macdonald_torus_difference_pair (N : ℕ) (q : QParameter) (t : TParameter)
    (r : ℕ) (hr : r ≤ N + 1) {f g : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    ∃ F G : MvPolynomial (Fin (N + 1)) ℂ,
      macdonaldDifferenceNumerator N q t r f = macdonaldDifferenceDenominator N * F ∧
      macdonaldDifferenceNumerator N q t r g = macdonaldDifferenceDenominator N * G ∧
      let A := torusPairIntegrand N q t (fun z => MvPolynomial.eval z F)
        (fun z => MvPolynomial.eval z g)
      let B := torusPairIntegrand N q t (fun z => MvPolynomial.eval z f)
        (fun z => MvPolynomial.eval z G)
      IntegrableOn A (qPlancherelTorus N) ∧ IntegrableOn B (qPlancherelTorus N) ∧
        (∫ θ in qPlancherelTorus N, A θ) = (∫ θ in qPlancherelTorus N, B θ) := by
  -- The approved range counts the possible sizes of a subset.
  let s : Fin (N + 2) := ⟨r, Nat.lt_succ_of_le hr⟩
  -- Symmetry gives the polynomial quotients of the cleared difference operators.
  obtain ⟨F, _, hF⟩ := DifferenceTriangular.exists_symmetric_quotient q t s hf
  obtain ⟨G, _, hG⟩ := DifferenceTriangular.exists_symmetric_quotient q t s hg
  refine ⟨F, G, hF, hG, ?_⟩
  -- Transfer the termwise identity back to the angle box with its normalization.
  have h := integral_pair_eq q t s hF hG
  obtain ⟨hiA, _, hA⟩ := integral_torus_eq_haar N (haarPairIntegrand q t F g) (continuous_pair q t F g)
  obtain ⟨hiB, _, hB⟩ := integral_torus_eq_haar N (haarPairIntegrand q t f G) (continuous_pair q t f G)
  simp only [pair_coe] at hiA hiB hA hB
  exact ⟨hiA, hiB, hA.trans ((congrArg _ h).trans hB.symm)⟩

end PathLaws.Macdonald
