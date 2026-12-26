module

public import PathLaws.Polymer.OCY.OcyQRayShift
public import PathLaws.Polymer.OCY.OcyQDetourShift

@[expose] public section

/-! Moving the vertical rays of a fixed-q Mellin–Barnes contour. -/

open MeasureTheory Set
open scoped Interval

namespace KPZErgodicity.GridTail

/-- BCF `445`. Use `bcf_ocy_q_vertical_ray_shift_of_radius` to move the two rays
at their common height. The horizontal connectors cancel in the decomposition
`bcf_mellinBarnes_integral_segments`. -/
theorem bcf_ocy_q_shift_vertical_rays (q : QParameter) (w w' : ℂ) (A B d α : ℝ)
    (hA : 1 / 2 < A) (hB : 1 / 2 < B) (hd : 0 < d) (G : ℂ → ℂ)
    (hG : Differentiable ℂ G)
    (hrad : Real.exp (Real.log q.1 * min A B) * ‖w‖ < ‖w'‖) :
    let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
    let f := fun s : ℂ => Complex.Gamma (-s) * Complex.Gamma (1 + s) *
      Complex.exp ((α : ℂ) * s) * G (z s) / (z s - w')
    let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
    let F := fun R t => f (mellinBarnesLine R d t).1 * (mellinBarnesLine R d t).2
    IntervalIntegrable (fun x => V x (-d)) volume A (1 / 2) →
    IntervalIntegrable (V (1 / 2)) volume (-d) d →
    IntervalIntegrable (fun x => V x d) volume (1 / 2) A →
    Integrable (F A) ∧ Integrable (F B) ∧ (∫ t, F A t) = ∫ t, F B t := by
  intro z f V F hb hm ht
  let W := fun x => Complex.I * ((∫ y in Iic (-d), V x y) + ∫ y in Ioi d, V x y)
  -- Apply the truncated rectangle identities between the ordered abscissae.
  obtain ⟨hu, htop, etop, hl, hbot, ebot⟩ :=
    bcf_ocy_q_vertical_ray_shift_of_radius q w w' (min A B) (max A B) d α
      min_le_max hd G hG hrad
  change ∀ x ∈ uIcc A B, IntegrableOn (V x) (Ioi d) at hu
  change ∀ x ∈ uIcc A B, IntegrableOn (V x) (Iic (-d)) at hl
  -- Combine the upper and lower identities with their respective orientations.
  have eW : W (min A B) = W (max A B) + (∫ x in min A B..max A B, V x d) -
      (∫ x in min A B..max A B, V x (-d)) := by
    dsimp only [W]
    rw [mul_add, mul_add]
    linear_combination etop + ebot
  have horiented : IntervalIntegrable (fun x => V x (-d)) volume A B ∧
      IntervalIntegrable (fun x => V x d) volume A B ∧
      W A = W B + (∫ x in A..B, V x d) - (∫ x in A..B, V x (-d)) := by
    rcases le_total A B with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle] at htop hbot eW
      exact ⟨hbot, htop, eW⟩
    · simp only [min_eq_right hle, max_eq_left hle] at htop hbot eW
      refine ⟨hbot.symm, htop.symm, ?_⟩
      rw [intervalIntegral.integral_symm (f := fun x => V x d) A B,
        intervalIntegral.integral_symm (f := fun x => V x (-d)) A B] at eW
      linear_combination -eW
  obtain ⟨hc₁, hc₂, hW⟩ := horiented
  have hmid : IntervalIntegrable (fun y => f (1 / 2 + (y : ℂ) * Complex.I)) volume (-d) d := by
    simpa only [V, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hm
  -- Decompose both contours, using the connector integrability to extend the horizontal edges.
  obtain ⟨hiA, heA⟩ := bcf_mellinBarnes_integral_segments f A d hA hd
    (hl A left_mem_uIcc) (hu A left_mem_uIcc) hb hmid ht
  obtain ⟨hiB, heB⟩ := bcf_mellinBarnes_integral_segments f B d hB hd
    (hl B right_mem_uIcc) (hu B right_mem_uIcc) (hc₁.symm.trans hb) hmid (ht.trans hc₂)
  refine ⟨hiA, hiB, ?_⟩
  -- Adding adjacent intervals cancels the extra connectors against the changes in the rays.
  have heNeg := intervalIntegral.integral_add_adjacent_intervals hc₁.symm hb
  have hePos := intervalIntegral.integral_add_adjacent_intervals ht hc₂
  rw [intervalIntegral.integral_symm (f := fun x => V x (-d)) A B] at heNeg
  change (∫ t, F A t) = ∫ t, F B t
  rw [heA, heB]
  simp only [W] at hW
  linear_combination hW + heNeg + hePos

end KPZErgodicity.GridTail
