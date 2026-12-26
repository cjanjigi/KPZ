module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux6
import GreensCDRP.Analysis.HeatMeasurable

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "Q" => (volume : Measure (ℝ × ℝ))

private theorem measurable_killedWalshKernel_right (σ : HalfLineSign) (p : ℝ × ℝ)
    (hx : 0 ≤ σ.1 * p.2) : Measurable (killedWalshKernel σ p) := by
  rw [show killedWalshKernel σ p = fun q => if 0 < q.1 ∧ 0 < σ.1 * q.2 then
    heat (p.1 - q.1) (σ.1 * p.2 - σ.1 * q.2) - heat (p.1 - q.1) (σ.1 * p.2 + σ.1 * q.2) else 0
    from funext fun _ => killedWalshKernel_eq hx]
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage (measurable_const.mul measurable_snd)))
    ((measurable_heat.comp (f := fun q : ℝ × ℝ => (p.1 - q.1, σ.1 * p.2 - σ.1 * q.2)) (by fun_prop)).sub
      (measurable_heat.comp (f := fun q : ℝ × ℝ => (p.1 - q.1, σ.1 * p.2 + σ.1 * q.2)) (by fun_prop)))
    measurable_const

private theorem integral_inv_sqrt_gap_window {a t : ℝ} (hat : a < t) :
    IntegrableOn (fun s => (Real.sqrt (t - s))⁻¹) (Ioo a t) ∧
      (∫ s in Ioo a t, (Real.sqrt (t - s))⁻¹) = 2 * Real.sqrt (t - a) := by
  let R := t - a
  have hpre (u : ℝ) : (fun s => u - s) ⁻¹' Ioo 0 R = Ioo (u - R) u := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  let F := fun s : ℝ => (Real.sqrt s)⁻¹
  have h := integrableOn_and_integral_inv_sqrt_gap (sub_pos.mpr hat)
  have h₁ := (volume : Measure ℝ).measurePreserving_sub_left R
  have h₂ := (volume : Measure ℝ).measurePreserving_sub_left t
  have h₁e := (MeasurableEquiv.subLeft R).measurableEmbedding
  have h₂e := (MeasurableEquiv.subLeft t).measurableEmbedding
  have h₁i := h₁.integrableOn_comp_preimage h₁e (f := F) (s := Ioo 0 R)
  have h₂i := h₂.integrableOn_comp_preimage h₂e (f := F) (s := Ioo 0 R)
  have h₁int := h₁.setIntegral_preimage_emb h₁e F (Ioo 0 R)
  have h₂int := h₂.setIntegral_preimage_emb h₂e F (Ioo 0 R)
  rw [hpre, sub_self] at h₁i h₁int
  rw [hpre, show t - R = a by dsimp [R]; ring] at h₂i h₂int
  exact ⟨h₂i.mpr (h₁i.mp h.1), h₂int.trans (h₁int.symm.trans h.2)⟩

private theorem killedWalshKernel_space_bounds (σ : HalfLineSign) (a T L : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (p : ℝ × ℝ), p.1 ≤ T → |p.2| ≤ L →
      0 ≤ σ.1 * p.2 → ∀ s : ℝ,
      (∀ y, 0 ≤ killedWalshKernel σ p (s, y)) ∧
      Integrable (fun y => killedWalshKernel σ p (s, y) * Real.exp (a * (σ.1 * y))) ∧
      (∫ y, killedWalshKernel σ p (s, y) * Real.exp (a * (σ.1 * y))) ≤ A ∧
      Integrable (fun y => killedWalshKernel σ p (s, y) ^ 2 * Real.exp (a * (σ.1 * y))) ∧
      (∫ y, killedWalshKernel σ p (s, y) ^ 2 * Real.exp (a * (σ.1 * y))) ≤
        (Ioo 0 p.1).indicator (fun s => B * (Real.sqrt (p.1 - s))⁻¹) s := by
  obtain ⟨K, hK, hk⟩ := GPlus_weighted_square_integral_le a T
  let A := Real.exp (|a| * L + T * a ^ 2 / 2)
  let B := K * Real.exp (|a| * L)
  refine ⟨A, B, Real.exp_pos _, mul_pos hK (Real.exp_pos _), fun p hp hx hsign s => ?_⟩
  by_cases hs : s ∈ Ioo 0 p.1
  · let r := p.1 - s
    have hr : 0 < r := sub_pos.mpr hs.2
    let w := fun y : ℝ => Real.exp (a * (σ.1 * y))
    let k := fun y => killedWalshKernel σ p (s, y)
    have hm : Measurable k := (measurable_killedWalshKernel_right σ p hsign).comp measurable_prodMk_left
    have hw : Measurable w := by fun_prop
    have hsg (y : ℝ) : heat r (σ.1 * p.2 - σ.1 * y) = heat r (p.2 - y) := by
      rcases σ.2 with ha | ha
      · simp only [ha, one_mul]
      · rw [ha, neg_one_mul, neg_one_mul, neg_sub_neg, heat_sub_comm]
    have hle (y : ℝ) : 0 ≤ k y ∧ k y ≤ heat r (p.2 - y) := by
      by_cases hy : 0 < σ.1 * y
      · dsimp only [k]
        rw [killedWalshKernel, dite_eq_left ⟨hs, hy⟩, ← hsg]
        exact GPlus_nonneg_le_heat hs.2 hsign hy.le
      · dsimp only [k]
        rw [killedWalshKernel, dite_eq_right (fun h => hy h.2)]
        exact ⟨le_rfl, HeatKernel.heat_nonneg _ _⟩
    have hσ : (σ.1 : ℝ) ^ 2 = 1 ∧ |(σ.1 : ℝ)| = 1 := by
      rcases σ.2 with h | h <;> rw [h] <;> norm_num
    have hac : a * (σ.1 * p.2) ≤ |a| * L := calc
      _ ≤ |a * (σ.1 * p.2)| := le_abs_self _
      _ = |a| * |p.2| := by rw [abs_mul, abs_mul, hσ.2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    let v : ℝ≥0 := NNReal.mk r hr.le
    have hv : v ≠ 0 := fun e => hr.ne' (congrArg NNReal.toReal e)
    obtain ⟨hF, hFint⟩ := GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp v hv (a * σ.1) p.2
    have hf : Integrable (fun y => heat r (p.2 - y) * w y) := by
      refine hF.congr (.of_forall fun y => ?_)
      change gaussianPDFReal 0 v (p.2 - y) * Real.exp (a * σ.1 * y) = heat r (p.2 - y) * w y
      dsimp only [w]
      rw [heat_eq_centered_gaussianPDFReal hr, mul_assoc]
    have hfi : (∫ y, heat r (p.2 - y) * w y) = Real.exp ((a * σ.1) * p.2 + r * (a * σ.1) ^ 2 / 2) := by
      simp_rw [heat_eq_centered_gaussianPDFReal hr, w, ← mul_assoc a σ.1]
      exact hFint
    have hkw : Integrable (fun y => k y * w y) := hf.mono' (hm.mul hw).aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (hle y).1 (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hle y).2 (Real.exp_nonneg _))
    obtain ⟨hi, hb⟩ := GPlus_signed_weighted_square hk σ hs.2
      (by linarith [hs.1]) hsign
    have hS : MeasurableSet {y | 0 < σ.1 * y} :=
      measurableSet_Ioi.preimage (measurable_const.mul measurable_id)
    have hrepr : (fun y => k y ^ 2 * w y) =
        {y | 0 < σ.1 * y}.indicator (fun y => GPlus p.1 (σ.1 * p.2) s (σ.1 * y) hs.2 ^ 2 * w y) := by
      funext y
      by_cases hy : y ∈ {y | 0 < σ.1 * y}
      · dsimp only [k]
        rw [killedWalshKernel, dite_eq_left ⟨hs, hy⟩, indicator_of_mem hy]
      · dsimp only [k]
        rw [killedWalshKernel, dite_eq_right (fun h => hy h.2), indicator_of_notMem hy, zero_pow (by decide), zero_mul]
    refine ⟨fun y => (hle y).1, hkw, ?_, ?_, ?_⟩
    · change (∫ y, k y * w y) ≤ A
      calc
        _ ≤ ∫ y, heat r (p.2 - y) * w y := integral_mono hkw hf fun y =>
          mul_le_mul_of_nonneg_right (hle y).2 (Real.exp_nonneg _)
        _ ≤ _ := by
          dsimp only [A]
          rw [hfi, Real.exp_le_exp, mul_pow, hσ.1, mul_one, mul_assoc]
          linarith [mul_le_mul_of_nonneg_right (show r ≤ T by dsimp [r]; linarith [hs.1]) (sq_nonneg a)]
    · change Integrable (fun y => k y ^ 2 * w y)
      rw [hrepr]
      exact (integrable_indicator_iff hS).mpr hi
    · change (∫ y, k y ^ 2 * w y) ≤ _
      rw [hrepr, integral_indicator hS, indicator_of_mem hs]
      refine hb.trans ?_
      dsimp only [B]
      rw [div_eq_mul_inv]
      gcongr
  · have hz (y : ℝ) : killedWalshKernel σ p (s, y) = 0 :=
      dite_eq_right (fun h => hs h.1)
    simp [hz, hs, A, Real.exp_nonneg]

private theorem killedWalshKernel_weighted_increment (σ : HalfLineSign) (a T L : ℝ)
    (hT : 0 < T) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (p p' : ℝ × ℝ), p.1 ≤ p'.1 → p'.1 ≤ T → |p.2| ≤ L → |p'.2| ≤ L →
        0 ≤ σ.1 * p.2 → 0 ≤ σ.1 * p'.2 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Integrable (fun q => (killedWalshKernel σ p q - killedWalshKernel σ p' q) ^ 2 *
        Real.exp (a * (σ.1 * q.2))) Q ∧
      (∫⁻ q, ENNReal.ofReal ((killedWalshKernel σ p q - killedWalshKernel σ p' q) ^ 2 *
        Real.exp (a * (σ.1 * q.2))) ∂Q) ≤ ENNReal.ofReal
        (A * (|p.1 - p'.1| + |p.2 - p'.2|) / δ ^ 2 +
          B * Real.sqrt (p'.1 - p.1 + δ)) := by
  obtain ⟨H, K, hH, hK, hk⟩ := killedWalshKernel_space_bounds σ a T L
  let A := 8 * H * T / Real.sqrt (2 * Real.pi)
  refine ⟨A, 8 * K, by dsimp [A]; positivity, by positivity, ?_⟩
  intro p p' ht ht' hx hx' hsign hsign' δ hδ hδ₁
  let a₀ := p.1 - δ
  let w := fun y : ℝ => Real.exp (a * (σ.1 * y))
  let k := killedWalshKernel σ p
  let k' := killedWalshKernel σ p'
  let F := fun q => (k q - k' q) ^ 2 * w q.2
  let D := |p.1 - p'.1| + |p.2 - p'.2|
  let c := 4 * D / (Real.sqrt (2 * Real.pi) * δ ^ 2)
  have hmeas : Measurable F := (((measurable_killedWalshKernel_right σ p hsign).sub
    (measurable_killedWalshKernel_right σ p' hsign')).pow_const 2).mul (by fun_prop)
  have hF0 (q) : 0 ≤ F q := by dsimp [F, w]; positivity
  let near (t s : ℝ) := (Ioo a₀ t).indicator (fun s => 2 * K * (Real.sqrt (t - s))⁻¹) s
  let major (s : ℝ) := (Ioo 0 T).indicator (fun _ => 2 * H * c) s + near p.1 s + near p'.1 s
  have hc0 : 0 ≤ c := by dsimp [c, D]; positivity
  have hconst0 (s : ℝ) : 0 ≤ (Ioo 0 T).indicator (fun _ => 2 * H * c) s :=
    indicator_nonneg (fun _ _ => by positivity) s
  have hnear0 (t s : ℝ) : 0 ≤ near t s := indicator_nonneg (fun _ _ => by positivity) s
  have hmajor0 (s : ℝ) : 0 ≤ major s :=
    add_nonneg (add_nonneg (hconst0 s) (hnear0 _ s)) (hnear0 _ s)
  have hsection (s : ℝ) : Integrable (fun y => F (s, y)) ∧ (∫ y, F (s, y)) ≤ major s := by
    obtain ⟨hn, hi, hb, hi2, hb2⟩ := hk p (ht.trans ht') hx hsign s
    obtain ⟨hn', hi', hb', hi2', hb2'⟩ := hk p' ht' hx' hsign' s
    have hnear (y : ℝ) : F (s, y) ≤ 2 * (k (s, y) ^ 2 * w y + k' (s, y) ^ 2 * w y) := by
      have h := mul_le_mul_of_nonneg_right
        (show (k (s, y) - k' (s, y)) ^ 2 ≤ 2 * (k (s, y) ^ 2 + k' (s, y) ^ 2) by
          nlinarith [sq_nonneg (k (s, y) + k' (s, y))]) (Real.exp_nonneg (a * (σ.1 * y)))
      dsimp only [F, w]
      linarith
    have hbig := (hi2.add hi2').const_mul (2 : ℝ)
    have hFi : Integrable (fun y => F (s, y)) :=
      hbig.mono' (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
        (.of_forall fun y => by rw [Real.norm_of_nonneg (hF0 _)]; exact hnear y)
    refine ⟨hFi, ?_⟩
    -- Near either terminal time the separate kernel squares control the difference.
    by_cases hs : a₀ < s
    · have hnle (t : ℝ) :
          2 * (Ioo 0 t).indicator (fun s => K * (Real.sqrt (t - s))⁻¹) s ≤ near t s := by
        by_cases hst : s ∈ Ioo 0 t
        · dsimp only [near]
          rw [indicator_of_mem hst, indicator_of_mem (show s ∈ Ioo a₀ t from ⟨hs, hst.2⟩), mul_assoc]
        · rw [indicator_of_notMem hst, mul_zero]
          exact hnear0 _ _
      calc
        _ ≤ ∫ y, 2 * (k (s, y) ^ 2 * w y + k' (s, y) ^ 2 * w y) :=
          integral_mono hFi hbig hnear
        _ ≤ near p.1 s + near p'.1 s := by
          rw [integral_const_mul, show (fun y => k (s, y) ^ 2 * w y + k' (s, y) ^ 2 * w y) =
            (fun y => k (s, y) ^ 2 * w y) + (fun y => k' (s, y) ^ 2 * w y) from rfl,
            integral_add' hi2 hi2', mul_add]
          exact add_le_add ((mul_le_mul_of_nonneg_left hb2 (by norm_num)).trans (hnle _))
            ((mul_le_mul_of_nonneg_left hb2' (by norm_num)).trans (hnle _))
        _ ≤ major s := by dsimp only [major]; linarith [hconst0 s]
    · -- Away from the singularity use the heat increment and the first-power spatial bound.
      by_cases hs0 : 0 < s
      · have hg : δ ≤ p.1 - s := by dsimp [a₀] at hs; linarith [le_of_not_gt hs]
        have hg' : δ ≤ p'.1 - s := by linarith
        have hsT : s ∈ Ioo 0 T := ⟨hs0, by linarith⟩
        have hfar (y : ℝ) : |k (s, y) - k' (s, y)| ≤ c := by
          dsimp only [k, k']
          rw [killedWalshKernel_eq hsign, killedWalshKernel_eq hsign']
          by_cases hy : 0 < σ.1 * y
          · simp only [ite_eq_left (show 0 < s ∧ 0 < σ.1 * y from ⟨hs0, hy⟩)]
            have h₁ := heat_sub_le_of_gap hδ hδ₁ hg hg'
              (σ.1 * p.2 - σ.1 * y) (σ.1 * p'.2 - σ.1 * y)
            have h₂ := heat_sub_le_of_gap hδ hδ₁ hg hg'
              (σ.1 * p.2 + σ.1 * y) (σ.1 * p'.2 + σ.1 * y)
            have he : |σ.1 * p.2 - σ.1 * p'.2| = |p.2 - p'.2| := by
              rw [← mul_sub, abs_mul, show |(σ.1 : ℝ)| = 1 by
                rcases σ.2 with h | h <;> rw [h] <;> norm_num, one_mul]
            rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, he] at h₁
            rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, he] at h₂
            rw [sub_sub_sub_comm]
            refine (abs_sub_le _ 0 _).trans ?_
            simp only [sub_zero, zero_sub, abs_neg]
            have hb := add_le_add h₁ h₂
            convert hb using 1
            dsimp only [c, D]
            ring
          · have hn : ¬ (0 < s ∧ 0 < σ.1 * y) := fun h => hy h.2
            simp only [ite_eq_right hn, sub_self, abs_zero]
            dsimp [c, D]
            positivity
        have hfarSq (y : ℝ) : F (s, y) ≤ c * (k (s, y) * w y + k' (s, y) * w y) := by
          have habs : |k (s, y) - k' (s, y)| ≤ k (s, y) + k' (s, y) := by
            have hn₁ : 0 ≤ k (s, y) := hn y
            have hn₂ : 0 ≤ k' (s, y) := hn' y
            simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hn₁, abs_of_nonneg hn₂] using
              abs_sub_le (k (s, y)) 0 (k' (s, y))
          have h := mul_le_mul (hfar y) habs (abs_nonneg _) (show 0 ≤ c by dsimp [c, D]; positivity)
          have hw := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (a * (σ.1 * y)))
          dsimp only [F, w]
          rw [← sq, sq_abs] at hw
          linarith
        calc
          _ ≤ ∫ y, c * (k (s, y) * w y + k' (s, y) * w y) :=
            integral_mono hFi ((hi.add hi').const_mul c) hfarSq
          _ ≤ 2 * H * c := by
            rw [integral_const_mul, show (fun y => k (s, y) * w y + k' (s, y) * w y) =
              (fun y => k (s, y) * w y) + (fun y => k' (s, y) * w y) from rfl, integral_add' hi hi']
            have h := mul_le_mul_of_nonneg_left (add_le_add hb hb') (show 0 ≤ c by dsimp [c, D]; positivity)
            linarith
          _ ≤ major s := by
            dsimp only [major]
            rw [indicator_of_mem hsT]
            linarith [hnear0 p.1 s, hnear0 p'.1 s]
      · have hz (y : ℝ) : F (s, y) = 0 := by
          simp only [F, k, k', killedWalshKernel_eq hsign, killedWalshKernel_eq hsign',
            ite_eq_right (show ¬ (0 < s ∧ 0 < σ.1 * y) from fun h => hs0 h.1),
            sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
        simp only [hz, integral_zero, hmajor0]
  have hiNear {t : ℝ} (ha : a₀ < t) : Integrable (near t) ∧
      (∫ s, near t s) = 4 * K * Real.sqrt (t - a₀) := by
    obtain ⟨hi, he⟩ := integral_inv_sqrt_gap_window ha
    refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr (hi.const_mul (2 * K)), ?_⟩
    dsimp only [near]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul, he]
    ring
  have ha₀ : a₀ < p.1 := by dsimp [a₀]; linarith
  have hiNear₁ := hiNear ha₀
  have hiNear₂ := hiNear (ha₀.trans_le ht)
  have hfarI : Integrable ((Ioo 0 T).indicator (fun _ : ℝ => 2 * H * c)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hmajorI : Integrable major := (hfarI.add hiNear₁.1).add hiNear₂.1
  have htime : Integrable (fun s => ∫ y : ℝ, F (s, y)) :=
    hmajorI.mono' (hmeas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (.of_forall fun s => by
        rw [Real.norm_of_nonneg (integral_nonneg fun y => hF0 (s, y))]
        exact (hsection s).2)
  have hF : Integrable F Q := by
    rw [Measure.volume_eq_prod ℝ ℝ, integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨.of_forall fun s => (hsection s).1, ?_⟩
    simpa only [Real.norm_of_nonneg (hF0 _)] using htime
  refine ⟨hF, ?_⟩
  change (∫⁻ q, ENNReal.ofReal (F q) ∂Q) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hF (.of_forall hF0)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ s, ∫ y, F (s, y) := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hF ⊢
      exact integral_prod _ hF
    _ ≤ ∫ s, major s := integral_mono htime hmajorI fun s => (hsection s).2
    _ ≤ _ := by
      change ∫ s, (((Ioo 0 T).indicator (fun _ => 2 * H * c) + near p.1) + near p'.1) s ≤ _
      rw [integral_add' (hfarI.add hiNear₁.1) hiNear₂.1, integral_add' hfarI hiNear₁.1,
        hiNear₁.2, hiNear₂.2, integral_indicator measurableSet_Ioo, integral_const,
        Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
      have hroot := Real.sqrt_le_sqrt (show p.1 - a₀ ≤ p'.1 - a₀ by linarith)
      have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 4 * K by positivity)
      rw [show p'.1 - a₀ = p'.1 - p.1 + δ by dsimp [a₀]; ring] at hm ⊢
      have he : T * (2 * H * c) = A * D / δ ^ 2 := by dsimp [A, c]; ring
      rw [he]
      linarith

private theorem dist_halfLine_coordinates {σ : HalfLineSign} (p q : halfLineDomain σ) :
    |p.1.1 - q.1.1| ≤ dist p q ∧ |p.1.2 - q.1.2| ≤ dist p q := by
  change _ ∧ _ ≤ dist p.1 q.1
  rw [show dist p q = dist p.1 q.1 from rfl, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private theorem moment64_of_eLpNorm_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℝ) (hm : Measurable X₁) (hm' : Measurable X₂) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm (fun ω => X₁ ω - X₂ ω) (ENNReal.ofReal 64) P ^ 2 ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (dist (X₁ ω) (X₂ ω) ^ (64 : ℝ)) ∂P) ≤
      ENNReal.ofReal (C ^ (32 : ℕ)) := by
  have hh := pow_le_pow_left' h 32
  have hmeas : AEStronglyMeasurable (fun ω => X₁ ω - X₂ ω) P := (hm.sub hm').aestronglyMeasurable
  rw [← pow_mul, ← ENNReal.ofReal_pow hC] at hh
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hmeas, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (64 : ℝ)),
    show 2 * 32 = (64 : ℕ) by norm_num, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show 1 / (64 : ℝ) * (64 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at hh
  convert hh using 1
  apply lintegral_congr
  intro ω
  simp only [Real.dist_eq, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg
    (abs_nonneg _) (by norm_num : 0 ≤ (64 : ℝ))]

private theorem halfLineWalsh_moment_of_weighted_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (σ : HalfLineSign) (θ : ℝ) (X : halfLineDomain σ → Ω → ℝ)
    (hX : ∀ p, Measurable (X p)) (R : ℝ) (hR : 0 < R) (C : ℝ≥0)
    (hXinc : ∀ p q, p.1.1 ≤ R → q.1.1 ≤ R →
      (∫⁻ z, ENNReal.ofReal ((killedWalshKernel σ p.1 z - killedWalshKernel σ q.1 z) ^ 2 *
        Real.exp (2 * σ.1 * θ * z.2)) ∂Q) < ⊤ →
      eLpNorm (fun ω => X p ω - X q ω) (ENNReal.ofReal 64) P ^ 2 ≤
        (C : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal
          ((killedWalshKernel σ p.1 z - killedWalshKernel σ q.1 z) ^ 2 *
            Real.exp (2 * σ.1 * θ * z.2)) ∂Q)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ p q, |p.1.1| ≤ R → |p.1.2| ≤ R → |q.1.1| ≤ R → |q.1.2| ≤ R →
        (∫⁻ ω, ENNReal.ofReal (dist (X p ω) (X q ω) ^ (64 : ℝ)) ∂P) ≤
          ENNReal.ofReal (A * dist p q ^ (4 : ℝ)) := by
  obtain ⟨A, B, hA, hB, hkernel⟩ := killedWalshKernel_weighted_increment σ (2 * θ) R R hR
  let M := 2 * R + 1
  let K := 2 * A * M + B * Real.sqrt (M + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L := ((C : ℝ) * K) ^ (32 : ℕ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro p q ht hx ht' hx'
  wlog horder : p.1.1 ≤ q.1.1 generalizing p q
  · simp_rw [dist_comm (X p _) (X q _), dist_comm p q]
    exact this q p ht' hx' ht hx (le_of_not_ge horder)
  by_cases he : p = q
  · subst q
    simp only [dist_self, Real.zero_rpow (by norm_num : (64 : ℝ) ≠ 0), ENNReal.ofReal_zero,
      lintegral_zero, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0), mul_zero, le_rfl]
  let d := dist p q
  have hd : 0 < d := dist_pos.mpr he
  have hdM : d ≤ M := by
    have h₂ := abs_sub_le p.1.1 0 q.1.1
    have h₃ := abs_sub_le p.1.2 0 q.1.2
    simp only [sub_zero, zero_sub, abs_neg] at h₂ h₃
    change dist p.1 q.1 ≤ _
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    dsimp [M]
    constructor <;> linarith
  -- Choose the time cutoff from the point separation so both bounds vanish together.
  let δ := Real.sqrt (Real.sqrt (d / M))
  let η := Real.sqrt δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    exact (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr ((div_le_one hM).mpr hdM)))
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hη₁ : η ≤ 1 := Real.sqrt_le_one.mpr hδ₁
  have hη₂ : η ^ 2 = δ := Real.sq_sqrt hδ.le
  have hδ₄ : δ ^ 4 = d / M := by
    dsimp [δ]
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hdEq : d = M * δ ^ 4 := by rw [hδ₄]; field_simp
  have hdδ : d ≤ M * δ := by
    rw [hdEq]
    gcongr
    exact pow_le_of_le_one hδ.le hδ₁ (by decide)
  have hδ₂η : δ ^ 2 ≤ η := by
    rw [← hη₂, ← pow_mul]
    exact pow_le_of_le_one hη hη₁ (by decide)
  obtain ⟨_, hkb⟩ := hkernel p.1 q.1 horder ((le_abs_self _).trans ht') hx hx'
    p.2.2.1 q.2.2.1 δ hδ hδ₁
  have hker :
      (∫⁻ z, ENNReal.ofReal ((killedWalshKernel σ p.1 z - killedWalshKernel σ q.1 z) ^ 2 *
        Real.exp (2 * σ.1 * θ * z.2)) ∂Q) ≤ ENNReal.ofReal (K * η) := by
    have hexp (z : ℝ × ℝ) : 2 * σ.1 * θ * z.2 = 2 * θ * (σ.1 * z.2) := by ring
    simp_rw [hexp]
    refine hkb.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨htd, hxd⟩ := dist_halfLine_coordinates p q
    have hfar : A * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) / δ ^ 2 ≤ 2 * A * M * η := calc
      _ ≤ A * (d + d) / δ ^ 2 := by gcongr
      _ = 2 * A * M * δ ^ 2 := by rw [hdEq]; field_simp; ring
      _ ≤ _ := by gcongr
    have hnear : B * Real.sqrt (q.1.1 - p.1.1 + δ) ≤ B * Real.sqrt (M + 1) * η := calc
      _ ≤ B * Real.sqrt (d + δ) := by
        have e : q.1.1 - p.1.1 = |p.1.1 - q.1.1| := by
          rw [abs_of_nonpos (sub_nonpos.mpr horder)]; ring
        rw [e]
        gcongr
      _ ≤ B * Real.sqrt ((M + 1) * δ) := by
        gcongr
        linarith
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ M + 1), mul_assoc]
    dsimp only [K]
    linarith
  have hnorm := (hXinc p q ((le_abs_self _).trans ht) ((le_abs_self _).trans ht')
      (hker.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul' le_rfl hker)
  have hnorm' : eLpNorm (fun ω => X p ω - X q ω) (ENNReal.ofReal 64) P ^ 2 ≤
      ENNReal.ofReal ((C : ℝ) * K * η) := by
    rwa [mul_assoc, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine (moment64_of_eLpNorm_sq_le P _ _ (hX p) (hX q) (by positivity) hnorm').trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h4 : dist p q ^ (4 : ℝ) = d ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast d 4
  rw [mul_pow, show η ^ (32 : ℕ) = (d / M) ^ (4 : ℕ) by
    rw [show (32 : ℕ) = 2 * (4 * 4) by norm_num, pow_mul, hη₂, pow_mul, hδ₄],
    h4]
  have hratio : d / M ≤ d := div_le_self hd.le hM₁
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 4) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- Existence in the continuous mild-solution class used in the well-posedness
argument for Dunlap–Sørensen `cor:phipmmeasurable`. The construction uses both
traces `eq:hlSHE-ic` and `eq:hlSHE-bc` on the domain of KS-E43. -/
theorem halfLineMildSolution_exists_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign) :
    ∃ U : halfLineDomain σ → Ω → ℝ, IsHalfLineContinuousMildSolution P W σ θ U := by
  -- Construct the Picard limit with its mild equation, traces, and moment growth.
  obtain ⟨U, hU, hsecond, hmom⟩ := exists_halfLineMildSolution_picard P W hW θ σ
  obtain ⟨f, hfc, hf, hfI⟩ := exists_continuous_halfLine_initial σ θ
  let X := fun p ω => U p ω - f p
  have hX (p : halfLineDomain σ) : Measurable (X p) :=
    (hU.1.1.comp measurable_prodMk_right).sub measurable_const
  -- The weighted kernel increment gives a fourth-power spatial and temporal
  -- bound for the sixty-fourth moment of the stochastic convolution.
  obtain ⟨Y, hYm, hYe, hYc⟩ := exists_halfLine_continuous_modification_of_moment P σ X hX
    (fun R hR => by
      obtain ⟨C, hC⟩ := hmom 64 (by norm_num) R hR
      obtain ⟨B, hB⟩ := exists_halfLineWalshReadout_increment_bound P W hW σ θ U hU
        f hf hfI 64 (by norm_num) R hC
      exact halfLineWalsh_moment_of_weighted_kernel P σ θ X hX R hR B hB)
  -- Add back the continuous deterministic term and keep the same Walsh operator.
  let V := fun p ω => f p + Y p ω
  have hVm : Measurable (fun z : Ω × halfLineDomain σ => V z.2 z.1) :=
    (hfc.measurable.comp measurable_snd).add hYm
  have hVe (p : halfLineDomain σ) : V p =ᵐ[P] U p := by
    filter_upwards [hYe p] with ω hω
    dsimp only [V, X] at hω ⊢
    rw [hω]
    ring
  exact continuous_mildSolution_of_modification P W σ θ U V hU hsecond hVm hVe
    (hYc.mono fun ω hω => hfc.add hω)

end PathLaws.KS

end
