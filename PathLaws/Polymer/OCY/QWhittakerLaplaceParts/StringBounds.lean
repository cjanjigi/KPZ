module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.OpenMoment
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringRecurrence
import all PathLaws.Measure.ComplexFredholmSeries

@[expose] public section

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def vNext (q : QParameter) (H : ℂ → ℂ) (x z : ℂ) :=
  H z * ((q.1 : ℂ) * (x - z) / (x - (q.1 : ℂ) * z))

private def vRow (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (n : ℕ) (t : ℝ) :=
  vTangent t / vC * ∏ l ∈ range n, f ((q.1 : ℂ) ^ l * vPoint a t)

private def vStrings {m : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : ℝ)
    (n : Fin m → ℕ) (r : Fin m → ℝ) :=
  let w := fun j => vPoint a (r j)
  (stringCauchy (fun j => (q.1 : ℂ) ^ n j * w j) w).det * ∏ j, vRow q f a (n j) (r j)

private def vAdd {m : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (k : ℕ)
    (n : Fin m → ℕ) (x : ℝ) (p : ℝ × (Fin m → ℝ)) :=
  let w := fun j => vPoint a (p.2 j)
  vStrings q f a n p.2 * (-((q.1 : ℂ) ^ k) / vC) *
    vForm (fun z => f z / z * ∏ j, (z - w j) / (z - (q.1 : ℂ) ^ n j * w j)) x p.1

private theorem vMem {m k : ℕ} {n : Fin m → ℕ} :
    n ∈ orderedLengths m k ↔ (∑ i, n i) = k ∧ ∀ i, 0 < n i := by
  rw [orderedLengths, mem_filter, mem_stringLengths]

private theorem vLength_le {m k : ℕ} {n : Fin m → ℕ} (hn : n ∈ orderedLengths m k) (j) :
    n j ≤ k := by
  rw [← (vMem.mp hn).1]
  exact single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ j)

-- Keep the earlier coordinate fixed. The quotient is bounded independently
-- of the later variable because its numerator differs from the denominator
-- by a constant multiple of the earlier coordinate.
private theorem vRatio_bound {ρ d : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hd : 0 < d)
    (x z : ℂ) (hgap : d ≤ ‖x - (ρ : ℂ) * z‖) :
    ‖(ρ : ℂ) * (x - z) / (x - (ρ : ℂ) * z)‖ ≤ 1 + ‖x‖ / d := by
  let u := x - (ρ : ℂ) * z
  have hu : 0 < ‖u‖ := hd.trans_le hgap
  have h : ‖(ρ : ℂ) * (x - z)‖ ≤ ‖u‖ + ‖x‖ := by
    rw [show (ρ : ℂ) * (x - z) = u - ((1 - ρ : ℝ) : ℂ) * x by unfold u; push_cast; ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hρ')]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) _
  rw [norm_div]
  apply (div_le_div_of_nonneg_right h hu.le).trans
  rw [add_div, div_self hu.ne']
  exact add_le_add_right (div_le_div₀ (norm_nonneg _) le_rfl hd hgap) _

private theorem vNext_multiplier (q : QParameter) {H : ℂ → ℂ} {b c a : ℝ}
    (hH : VMultiplier b a H) (hc : 0 < c) (hbc : b < q.1 * c) (s : ℝ) :
    VMultiplier c a (vNext q H (vPoint b s)) := by
  obtain ⟨hm, hh, B, hB, hbound⟩ := hH
  let x := vPoint b s
  let d := (q.1 * c - b) * Real.tan φ / (1 + Real.tan φ)
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr hbc) tan_φ_pos) (by positivity [tan_φ_pos])
  have hsub := Set.Icc_subset_Icc (mul_le_mul_of_nonneg_right
    (hbc.trans (mul_lt_of_lt_one_left hc q.2.2)).le tan_φ_pos.le) (le_refl (a * Real.tan φ))
  have hgap (z : ℂ) (hz : c * Real.tan φ ≤ sectorMargin z) : d ≤ ‖x - (q.1 : ℂ) * z‖ := by
    have h := sectorMargin_sub_le ((q.1 : ℂ) * z) x
    rw [norm_sub_rev, sectorMargin_scale, ray_margin] at h
    apply (div_le_iff₀ (by positivity [tan_φ_pos] : 0 < 1 + Real.tan φ)).mpr
    linarith only [h, mul_le_mul_of_nonneg_left hz q.2.1.le]
  refine ⟨hm.mul (by unfold x; fun_prop : Measurable
    (fun z => (q.1 : ℂ) * (x - z) / (x - (q.1 : ℂ) * z))), ?_, B * (1 + ‖x‖ / d), by positivity, ?_⟩
  · intro z hz
    exact (hh z (hsub hz)).mul ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
        (norm_pos_iff.mp (hd.trans_le (hgap z hz.1))))
  · intro z hz
    rw [vNext, norm_mul]
    exact mul_le_mul (hbound z (hsub hz)) (vRatio_bound q.2.1 q.2.2.le hd x z (hgap z hz.1))
      (norm_nonneg _) hB.le

private theorem vPower_gap (q : QParameter) (a x : ℝ) (n : ℕ) (h : x ≠ q.1 ^ n * a) :
    ∃ d > 0, ∀ s t, d ≤ ‖vPoint x s - (q.1 : ℂ) ^ n * vPoint a t‖ := by
  have ht := tan_φ_pos
  refine ⟨|x - q.1 ^ n * a| * Real.tan φ / (1 + Real.tan φ),
    div_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr h)) ht) (by positivity), fun s t => ?_⟩
  have h₁ := sectorMargin_sub_le (vPoint x s) ((q.1 : ℂ) ^ n * vPoint a t)
  have h₂ := sectorMargin_sub_le ((q.1 : ℂ) ^ n * vPoint a t) (vPoint x s)
  rw [norm_sub_rev] at h₂
  rw [vString_margin, ray_margin] at h₁ h₂
  rw [div_le_iff₀ (by positivity : 0 < 1 + Real.tan φ), ← abs_of_pos ht, ← abs_mul, abs_of_pos ht, abs_le]
  constructor <;> linarith

private theorem vContract (q : QParameter) (a t : ℝ) (l : ℕ) :
    (q.1 : ℂ) ^ l * vPoint a t = vPoint (q.1 ^ l * a) (q.1 ^ l * t) := by
  simp only [vPoint, qLaplaceContour, abs_mul, abs_of_pos (pow_pos q.2.1 l), Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem vRow_integrable (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Set.Ioo (0 : ℝ) 1) {b : ℝ} {H : ℂ → ℂ} (hH : VMultiplier b a.1 H)
    (n : ℕ) (hn : 0 < n) (hb : b ≤ q.1 ^ (n - 1) * a.1) :
    Integrable (vRow q (vBody N q γ * H) a.1 n) := by
  obtain ⟨hm, _, B, hB, hbound⟩ := hH
  let f := vBody N q γ * H
  let z := fun (l : ℕ) (t : ℝ) => (q.1 : ℂ) ^ l * vPoint a.1 t
  have hH' (l : ℕ) (hl : l < n) (t : ℝ) : ‖H (z l t)‖ ≤ B := by
    apply hbound
    rw [vString_margin]
    exact ⟨mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one q.2.1.le q.2.2.le (by omega)) a.2.1.le)) tan_φ_pos.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left a.2.1.le
        (pow_le_one₀ q.2.1.le q.2.2.le)) tan_φ_pos.le⟩
  let M := 1 / oneGap a.1 ^ (N + 1) * B
  have hM : 0 < M := mul_pos (div_pos one_pos (pow_pos (oneGap_pos a) _)) hB
  have htail (l : ℕ) (hl : l < n) (t : ℝ) : ‖f (z l t)‖ ≤ M := by
    rw [show ∀ u, f u = vBody N q γ u * H u from fun _ => rfl, norm_mul]
    apply mul_le_mul _ (hH' l hl t) (norm_nonneg _) (by positivity [oneGap_pos a])
    unfold z
    rw [vContract]
    apply (vBody_bound N q γ a _ _ (mul_pos (pow_pos q.2.1 _) a.2.1)
      (mul_le_of_le_one_left a.2.1.le (pow_le_one₀ q.2.1.le q.2.2.le))).trans
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos).le) (abs_nonneg _)))
      (pow_pos (oneGap_pos a) _).le
  -- Keep the uncontracted exponential for integrability of the whole row.
  let S := (range n).erase 0
  have he : vRow q f a.1 n = fun t => vForm (vBody N q γ) a.1 t *
      (H (z 0 t) * (∏ l ∈ S, f (z l t)) / vC) := by
    funext t
    rw [vRow, ← mul_prod_erase _ _ (mem_range.mpr hn)]
    change _ * (f (z 0 t) * ∏ l ∈ S, f (z l t)) = _
    rw [show ∀ u, f u = vBody N q γ u * H u from fun _ => rfl, show z 0 t = vPoint a.1 t by simp [z], vForm]
    ring
  rw [he]
  refine ((integrable_vBody N q γ a).norm.mul_const (B * M ^ S.card / ‖vC‖)).mono' ?_ ?_
  · have hf : Measurable f := (measurable_vBody N q γ).mul hm
    have hz (l) : Measurable (z l) := (vPoint_continuous _).measurable.const_mul _
    exact ((measurable_vForm (measurable_vBody N q γ) _).mul (((hm.comp (hz 0)).mul
      (Finset.measurable_prod _ fun l _ => hf.comp (hz l))).div_const _)).aestronglyMeasurable
  · apply ae_of_all
    intro t
    rw [norm_mul, norm_div, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul (hH' 0 hn t) _ (prod_nonneg fun _ _ => norm_nonneg _) hB.le
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl =>
      htail l (mem_range.mp (mem_of_mem_erase hl)) t

private theorem vStrings_integrable {m k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Set.Ioo (0 : ℝ) 1) {b : ℝ} {H : ℂ → ℂ} (hH : VMultiplier b a.1 H)
    (n : Fin m → ℕ) (hn : n ∈ orderedLengths m k) (hb : b ≤ q.1 ^ (k - 1) * a.1) :
    Integrable (vStrings q (vBody N q γ * H) a.1 n) := by
  let f := vBody N q γ * H
  have hi (j) := vRow_integrable N q γ a hH (n j) ((vMem.mp hn).2 j)
    (hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q.2.1.le q.2.2.le
      (Nat.sub_le_sub_right (vLength_le hn j) 1)) a.2.1.le))
  have hrow : Integrable (fun r : Fin m → ℝ => ∏ j, vRow q f a.1 (n j) (r j)) :=
    Integrable.fintype_prod hi
  let K := fun (r : Fin m → ℝ) i j => ((q.1 : ℂ) ^ n i * vPoint a.1 (r i) - vPoint a.1 (r j))⁻¹
  have hmat : Measurable (fun r => (Matrix.of (K r)).det) := by
    apply continuous_id.matrix_det.measurable.comp
    refine Measurable.of_eval_matrix _ fun i j => ?_
    have hw (l : Fin m) : Measurable (fun r : Fin m → ℝ => vPoint a.1 (r l)) := (vPoint_continuous a.1).measurable.comp (measurable_pi_apply l)
    exact (((hw i).const_mul _).sub (hw j)).inv
  -- Each positive length separates the row endpoint from the base contour.
  choose d hd hgap using fun i => vPower_gap q a.1 a.1 (n i)
    (mul_lt_of_lt_one_left a.2.1 (pow_lt_one₀ q.2.1.le q.2.2 ((vMem.mp hn).2 i).ne')).ne'
  refine (hrow.norm.const_mul ((Real.sqrt m) ^ m * ∏ i, (d i)⁻¹)).mono'
    (hmat.aestronglyMeasurable.mul hrow.aestronglyMeasurable) ?_
  apply ae_of_all
  intro r
  rw [vStrings, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact norm_fredholmIntegrand_le (K r) (fun i => (d i)⁻¹) m id fun i j => by
    dsimp only [K, id_eq]
    rw [norm_inv, norm_sub_rev]
    simpa only [one_div] using one_div_le_one_div_of_le (hd i) (hgap i (r j) (r i))

private theorem vAdd_integrable {m k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a x : Set.Ioo (0 : ℝ) 1) {b : ℝ} {H : ℂ → ℂ} (hH : VMultiplier b a.1 H)
    (n : Fin m → ℕ) (hn : n ∈ orderedLengths m k) (hb : b ≤ q.1 ^ (k - 1) * a.1)
    (hx : x.1 ∈ Set.Icc b a.1) (hsep : ∀ j, x.1 ≠ q.1 ^ n j * a.1) :
    Integrable (vAdd q (vBody N q γ * H) a.1 k n x.1) (volume.prod volume) := by
  let f := vBody N q γ * H
  have hi := (vStrings_integrable N q γ a hH n hn hb).mul_const (-((q.1 : ℂ) ^ k) / vC)
  obtain ⟨hm, _, B, hB, hbound⟩ := hH
  choose d hd hgap using fun j => vPower_gap q a.1 x.1 (n j) (hsep j)
  let A := fun i => (1 + (d i)⁻¹) / q.1 ^ n i
  have hA (i) : 0 < A i := div_pos (by positivity [hd i]) (pow_pos q.2.1 _)
  let c := γ.1 * (1 - q.1) * Real.cos φ / 2
  have hc : 0 < c := half_pos (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos)
  let L := ((m + 1).factorial : ℝ) / c ^ (m + 1) * Real.exp c
  let C := B / (oneGap a.1 ^ (N + 1) * x.1) * (∏ i, A i) * 2
  have hC : 0 < C := mul_pos (mul_pos (div_pos hB (mul_pos (pow_pos (oneGap_pos a) _) x.2.1))
    (prod_pos fun _ _ => hA _)) two_pos
  let G := fun p : ℝ × (Fin m → ℝ) => vForm (fun z => f z / z *
    ∏ j, (z - vPoint a.1 (p.2 j)) / (z - (q.1 : ℂ) ^ n j * vPoint a.1 (p.2 j))) x.1 p.1
  have hG : Measurable G := by
    have hz : Measurable (fun p : ℝ × (Fin m → ℝ) => vPoint x.1 p.1) := (vPoint_continuous x.1).measurable.comp measurable_fst
    have hf : Measurable f := (measurable_vBody N q γ).mul hm
    refine (((hf.comp hz).div hz).mul (Finset.measurable_prod _ fun j _ => ?_)).mul
      ((measurable_qLaplaceContour 0).snd.comp measurable_fst)
    have hw : Measurable (fun p : ℝ × (Fin m → ℝ) => vPoint a.1 (p.2 j)) := (vPoint_continuous a.1).measurable.comp ((measurable_pi_apply j).comp measurable_snd)
    exact (hz.sub hw).div (hz.sub (hw.const_mul _))
  -- Bound all interactions by a polynomial in the new coordinate alone.
  have hG' (p : ℝ × (Fin m → ℝ)) : ‖G p‖ ≤ C * L * Real.exp (-c * |p.1|) := by
    let z := vPoint x.1 p.1
    let w := fun j => vPoint a.1 (p.2 j)
    have hz : ‖z‖ ≤ 1 + |p.1| := by
      unfold z vPoint
      rw [ray_eq_sectorPoint]
      exact sectorPoint_norm_upper _ _ _ x.2 (abs_nonneg _)
    have hr (i) : ‖(z - w i) / (z - (q.1 : ℂ) ^ n i * w i)‖ ≤ A i * (1 + |p.1|) := by
      have ht := vRatio_bound (pow_pos q.2.1 (n i)) (pow_le_one₀ q.2.1.le q.2.2.le)
        (hd i) z (w i) (by rw [Complex.ofReal_pow]; exact hgap i _ _)
      rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos q.2.1 _).le,
        Complex.ofReal_pow] at ht
      unfold A
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos q.2.1 _)]
      apply ht.trans
      rw [add_mul, one_mul, inv_mul_eq_div]
      linarith only [div_le_div_of_nonneg_right hz (hd i).le, abs_nonneg p.1]
    have hprod := prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _) (fun j _ => hr j)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
    have he := vBody_bound N q γ a x.1 p.1 x.2.1 hx.2
    rw [show γ.1 * (1 - q.1) * Real.cos φ = 2 * c by unfold c; ring] at he
    have hh := hbound z (by rw [ray_margin]; exact ⟨mul_le_mul_of_nonneg_right hx.1 tan_φ_pos.le,
      mul_le_mul_of_nonneg_right hx.2 tan_φ_pos.le⟩)
    have hv := mul_le_mul he hh (norm_nonneg _) ((norm_nonneg _).trans he)
    have hv' := div_le_div₀ ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hv)
      hv x.2.1 (vPoint_norm x.1 p.1)
    dsimp only [G, vForm, f, Pi.mul_apply]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_prod]
    have hg := mul_le_mul hv' hprod (prod_nonneg fun _ _ => norm_nonneg _)
      ((div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans hv')
    refine (mul_le_mul hg (qLaplaceContour_tangent_bound 0 p.1) (norm_nonneg _)
      ((mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (prod_nonneg fun _ _ => norm_nonneg _)).trans hg)).trans ?_
    calc
      _ = C * ((1 + |p.1|) ^ m * Real.exp (-(2 * c) * |p.1|)) := by unfold C; ring
      _ ≤ C * ((1 + |p.1|) ^ (m + 1) * Real.exp (-(2 * c) * |p.1|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by simp) (Nat.le_succ m)) (Real.exp_pos _).le) hC.le
      _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left (polynomial_exp_le m hc (abs_nonneg _)) hC.le
  have hmaj := ((integrable_exp_neg_mul_abs c hc).const_mul (C * L)).mul_prod hi.norm
  refine hmaj.mono' ((hi.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd).mul hG.aestronglyMeasurable) ?_
  apply ae_of_all
  intro p
  rw [vAdd, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG' p) (norm_nonneg _)

end
end

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def vResidue {m : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (k : ℕ)
    (n : Fin m → ℕ) (r : Fin m → ℝ) (j : Fin m) :=
  let w := fun i => vPoint a (r i)
  let y := fun i => (q.1 : ℂ) ^ n i * w i
  vStrings q f a n r * (-((q.1 : ℂ) ^ k)) *
    (f (y j) / y j * (∏ l, (y j - w l)) / ∏ l ∈ univ.erase j, (y j - y l))

private def vInsert {m : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (k : ℕ)
    (j : Fin (m + 1)) (n : Fin m → ℕ) (r : Fin (m + 1) → ℝ) :=
  vAdd q f a k n a (r j, r ∘ j.succAbove)

private theorem vProd_erase {m : ℕ} (j : Fin (m + 1)) (g : Fin (m + 1) → ℂ) :
    ∏ i ∈ univ.erase j, g i = ∏ i, g (j.succAbove i) := by
  symm
  apply prod_bij (fun i _ => j.succAbove i)
  · exact fun i _ => mem_erase.mpr ⟨j.succAbove_ne i, mem_univ _⟩
  · exact fun _ _ _ _ h => j.succAbove_right_injective h
  · intro l hl
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hl)
    exact ⟨i, mem_univ _, rfl⟩
  · intros
    rfl

-- The last evaluation of f belongs to the new residue. All row
-- tangents stay at their original bases.
private theorem vRows_extend {m : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : ℝ)
    (n : Fin m → ℕ) (r : Fin m → ℝ) (j : Fin m) (hj : 0 < n j) :
    (∏ i, vRow q f a (n i) (r i)) =
      (∏ i, vRow q f a (decreaseString j n i) (r i)) *
        f ((q.1 : ℂ) ^ (n j - 1) * vPoint a (r j)) := by
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul univ
    (fun i => vRow q f a (decreaseString j n i) (r i)) (mem_univ j), mul_assoc]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [decreaseString, update_of_ne (ne_of_mem_erase hi)]
  · rw [decreaseString, update_self, vRow, vRow, mul_assoc, ← prod_range_succ, Nat.sub_add_cancel hj]

private theorem vPredecessors {m k : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : Set.Ioo (0 : ℝ) 1)
    (n : Fin (m + 1) → ℕ) (hn : n ∈ orderedLengths (m + 1) (k + 1))
    (r : Fin (m + 1) → ℝ) (hr : Injective r) :
    (∑ j, if n j = 1 then vInsert q f a.1 k j (n ∘ j.succAbove) r
      else vResidue q f a.1 k (decreaseString j n) r j) =
      (1 - (q.1 : ℂ) ^ (k + 1)) * vStrings q f a.1 n r := by
  let Q := (q.1 : ℂ)
  let w := fun j => vPoint a.1 (r j)
  let y := fun j => Q ^ n j * w j
  let u := fun j => Q ^ (n j - 1) * w j
  let rows := fun l : Fin (m + 1) → ℕ => ∏ i, vRow q f a.1 (l i) (r i)
  obtain ⟨hs, hp⟩ := vMem.mp hn
  have h := openV_string_recurrence q a n hp hs r hr
  change _ = (1 - Q ^ (k + 1)) * ((stringCauchy y w).det * rows n)
  rw [← mul_assoc, ← h, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : n j = 1
  · -- Dropping the singleton leaves the minor on the remaining coordinates.
    have hu : u j = w j := by simp only [u, hj, Nat.sub_self, pow_zero, one_mul]
    have hrow : rows n = vTangent (r j) / vC * f (w j) *
        ∏ i, vRow q f a.1 (n (j.succAbove i)) (r (j.succAbove i)) := by
      unfold rows
      rw [Fin.prod_univ_succAbove _ j, hj, vRow, prod_range_one, pow_zero, one_mul]
    rw [ite_eq_left hj, ite_eq_left hj, hrow, vProd_erase]
    change vInsert _ _ _ _ _ _ _ = -Q ^ k / u j * _ * _
    rw [hu]
    dsimp only [vInsert, vAdd, vStrings, vForm, comp_apply, y, w, Q, Function.comp_def]
    ring
  · -- Shortening a longer string updates precisely one Cauchy row.
    let l := decreaseString j n
    have hy : (fun i => Q ^ l i * w i) = update y j (u j) := by
      funext i
      by_cases hi : i = j
      · subst i; simp only [l, decreaseString, update_self, u]
      · simp only [l, decreaseString, update_of_ne hi, y]
    have hu : update y j (u j) j = u j := update_self ..
    have hd : (∏ i ∈ univ.erase j, (u j - update y j (u j) i)) =
        ∏ i ∈ univ.erase j, (u j - y i) := prod_congr rfl fun i hi => by
      rw [update_of_ne (ne_of_mem_erase hi)]
    rw [ite_eq_right hj, ite_eq_right hj]
    change (stringCauchy (fun i => Q ^ l i * w i) w).det * rows l * (-Q ^ k) *
      (f ((fun i => Q ^ l i * w i) j) / ((fun i => Q ^ l i * w i) j) *
      (∏ i, ((fun i => Q ^ l i * w i) j - w i)) /
      ∏ i ∈ univ.erase j, ((fun i => Q ^ l i * w i) j - (fun i => Q ^ l i * w i) i)) =
      (-Q ^ k / u j) * (((∏ i, (u j - w i)) / ∏ i ∈ univ.erase j, (u j - y i)) *
        (stringCauchy (update y j (u j)) w).det) * rows n
    have hh : rows n = rows l * f (u j) := vRows_extend q f a.1 n r j (hp j)
    rw [hy, hu, hd, hh]
    ring

-- For fixed j the singleton predecessors correspond bijectively to
-- ordered positive lengths on the other m coordinates.
private theorem sum_vSingleton {m k : ℕ} (j : Fin (m + 1)) (G : (Fin m → ℕ) → ℂ) :
    (∑ n ∈ (orderedLengths (m + 1) (k + 1)).filter (fun n => n j = 1), G (n ∘ j.succAbove)) =
      ∑ n ∈ orderedLengths m k, G n := by
  let ins := fun n : Fin m → ℕ => j.insertNth (α := fun _ => ℕ) 1 n
  apply sum_bij' (fun n _ => n ∘ j.succAbove) (fun n _ => ins n)
  · intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    obtain ⟨hs, hp⟩ := vMem.mp hn
    rw [Fin.sum_univ_succAbove _ j, h, add_comm, Nat.add_right_cancel_iff] at hs
    exact vMem.mpr ⟨hs, fun i => hp _⟩
  · intro n hn
    obtain ⟨hs, hp⟩ := vMem.mp hn
    refine mem_filter.mpr ⟨vMem.mpr ⟨?_, ?_⟩, Fin.insertNth_apply_same ..⟩
    · rw [Fin.sum_univ_succAbove _ j]
      simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hs, add_comm]
    · intro i
      rcases eq_or_ne i j with rfl | hi
      · simp [ins]
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simpa only [ins, Fin.insertNth_apply_succAbove] using hp l
  · exact fun n hn => Fin.insertNth_eq_iff.mpr ⟨(mem_filter.mp hn).2.symm, rfl⟩
  · exact fun _ _ => Fin.insertNth_comp_succAbove ..
  · intros; rfl

private theorem sum_vLong {m k : ℕ} (j : Fin m) (G : (Fin m → ℕ) → ℂ) :
    (∑ n ∈ (orderedLengths m (k + 1)).filter (fun n => n j ≠ 1), G (decreaseString j n)) =
      ∑ n ∈ orderedLengths m k, G n := by
  apply sum_bij' (fun n _ => decreaseString j n) (fun n _ => increaseString j n)
  · intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    obtain ⟨hs, hp⟩ := vMem.mp hn
    refine vMem.mpr ⟨by rw [sum_decreaseString j n (hp j), hs, Nat.add_sub_cancel], fun i => ?_⟩
    by_cases hi : i = j
    · subst i; rw [decreaseString, update_self]; have := hp j; omega
    · rw [decreaseString, update_of_ne hi]; exact hp i
  · intro n hn
    obtain ⟨hs, hp⟩ := vMem.mp hn
    refine mem_filter.mpr ⟨vMem.mpr ⟨by rw [sum_increaseString, hs], fun i => ?_⟩, ?_⟩
    · by_cases hi : i = j
      · subst i; rw [increaseString, update_self]; omega
      · rw [increaseString, update_of_ne hi]; exact hp i
    · rw [increaseString, update_self]; have := hp j; omega
  · exact fun n hn => increase_decreaseString j n ((vMem.mp (mem_filter.mp hn).1).2 j)
  · exact fun _ _ => decrease_increaseString ..
  · intros; rfl

/-- The endpoint form of BCF `mukprop` grouped at fixed dimension.
Combine all extensions before integration, so no separate collision
denominator needs to be bounded on the product of the common contours. -/
private theorem vRegroup {m k : ℕ} (q : QParameter) (f : ℂ → ℂ) (a : Set.Ioo (0 : ℝ) 1)
    (r : Fin (m + 1) → ℝ) (hr : Injective r) :
    (∑ n ∈ orderedLengths (m + 1) k, ∑ j, vResidue q f a.1 k n r j) +
      (∑ j, ∑ n ∈ orderedLengths m k, vInsert q f a.1 k j n r) =
      (1 - (q.1 : ℂ) ^ (k + 1)) * ∑ n ∈ orderedLengths (m + 1) (k + 1), vStrings q f a.1 n r := by
  rw [mul_sum, sum_comm, ← sum_add_distrib]
  let G := fun n : Fin (m + 1) → ℕ => fun j : Fin (m + 1) =>
    if n j = 1 then vInsert q f a.1 k j (n ∘ j.succAbove) r
    else vResidue q f a.1 k (decreaseString j n) r j
  refine Eq.trans (b := ∑ j, ∑ n ∈ orderedLengths (m + 1) (k + 1), G n j) ?_ ?_
  · apply sum_congr rfl
    intro j _
    rw [← sum_vLong (k := k) j (fun n => vResidue q f a.1 k n r j),
      ← sum_vSingleton (k := k) j (fun n => vInsert q f a.1 k j n r), sum_filter, sum_filter,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : n j = 1 <;> simp [G, h]
  · rw [sum_comm]
    exact sum_congr rfl (fun n hn => vPredecessors q f a n hn r hr)

end
end
