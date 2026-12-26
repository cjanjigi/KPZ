module

public import PathLaws.Measure.ComplexFredholmOpenContour
public import PathLaws.Polymer.OCY.OcyHomotopyRowBounds
public import PathLaws.Polymer.OCY.OcyHomotopyRowBoundsAux
public import PathLaws.Polymer.OCY.OcyOuterEndpointLimitAux

@[expose] public section

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology BigOperators

namespace KPZErgodicity.GridTail

noncomputable section

private theorem homotopy_chart_speed (θ : Ici (1 : ℝ)) :
    ∃ M > (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ r,
      ‖deriv (bcfSteepChartHomotopy θ a) r‖ ≤ M := by
  let φ := Real.pi / 8
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [φ]; linarith only [Real.pi_pos]) (by dsimp [φ]; linarith only [Real.pi_pos])
  -- The original chart depends only on imaginary height and its absolute value.
  let L := |Real.cos φ / Real.sin φ| + 1
  let V (z : ℂ) : ℂ := (bcfOcyContour (z.im / Real.sin φ)).1
  have hV (z w : ℂ) : ‖V z - V w‖ ≤ L * ‖z - w‖ := by
    have hv (z : ℂ) :
        V z = ((1 - Real.cos φ / Real.sin φ * |z.im| : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      change ((1 - Real.cos φ * |z.im / Real.sin φ| : ℝ) : ℂ) +
        ((Real.sin φ * (z.im / Real.sin φ) : ℝ) : ℂ) * Complex.I = _
      rw [abs_div, abs_of_pos hs, show Real.sin φ * (z.im / Real.sin φ) = z.im by
        field_simp [hs.ne'], div_mul_eq_mul_div, mul_div_assoc]
    rw [hv, hv, add_sub_add_comm, ← Complex.ofReal_sub, ← sub_mul, ← Complex.ofReal_sub]
    have hi : |z.im - w.im| ≤ ‖z - w‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
    have hr : |(1 - Real.cos φ / Real.sin φ * |z.im|) -
        (1 - Real.cos φ / Real.sin φ * |w.im|)| ≤
        |Real.cos φ / Real.sin φ| * ‖z - w‖ := by
      rw [show (1 - Real.cos φ / Real.sin φ * |z.im|) -
        (1 - Real.cos φ / Real.sin φ * |w.im|) =
        (Real.cos φ / Real.sin φ) * (|w.im| - |z.im|) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_abs_sub_abs_le_abs_sub _ _).trans (abs_sub_comm w.im z.im ▸ hi)) (abs_nonneg _)
    exact (norm_add_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      dsimp only [L]
      rw [add_mul, one_mul]
      exact add_le_add hr hi)
  let M : ℝ := 2 * (L + 1)
  have hM : 0 < M := by dsimp [M, L]; positivity
  refine ⟨M, hM, fun a ha r => ?_⟩
  have hLip : LipschitzWith M.toNNReal (bcfSteepChartHomotopy θ a) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hsteep := (bcf_steep_chart_lipschitz θ).dist_le_mul x y
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat] at hsteep
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hM.le]
    change ‖((1 - (a : ℂ)) * V (bcfSteepChart θ x) + (a : ℂ) * bcfSteepChart θ x) -
      ((1 - (a : ℂ)) * V (bcfSteepChart θ y) + (a : ℂ) * bcfSteepChart θ y)‖ ≤ _
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha.1, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    calc
      _ ≤ 1 * (L * ‖bcfSteepChart θ x - bcfSteepChart θ y‖) +
          1 * ‖bcfSteepChart θ x - bcfSteepChart θ y‖ := by
        exact add_le_add (mul_le_mul (sub_le_self _ ha.1) (hV _ _) (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
      _ ≤ M * |x - y| := by
        dsimp only [M]
        rw [one_mul, one_mul, ← add_one_mul, mul_comm 2, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsteep (by dsimp [L]; positivity)
  simpa only [Real.coe_toNNReal _ hM.le] using norm_deriv_le_of_lipschitz hLip (x₀ := r)

local notation "normFactor" => (2 * Real.pi * Complex.I : ℂ)

private theorem deriv_affine_cutoff (γ : ℝ → ℂ) (R s : ℝ) :
    deriv (fun t : ℝ => γ (2 * R * t - R)) s = (2 * R) • deriv γ (2 * R * s - R) := by
  calc
    _ = (2 * R) • deriv (fun x => γ (x - R)) (2 * R * s) :=
      deriv_comp_mul_left (2 * R) (fun x => γ (x - R)) s
    _ = _ := by
      simp only [sub_eq_add_neg, deriv_comp_add_const]

private theorem affine_cutoff_image {R : ℝ} (hR : 0 < R) :
    (fun s : ℝ => 2 * R * s - R) '' Icc 0 1 = Icc (-R) R := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by nlinarith only [ht.1, hR], by nlinarith only [ht.2, hR]⟩
  · intro hy
    refine ⟨(y + R) / (2 * R), ⟨div_nonneg (by linarith only [hy.1]) (by positivity), ?_⟩, ?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
      linarith only [hy.2]
    · field_simp [hR.ne']
      ring

private theorem affine_cutoff_coefficient {m : ℕ} (K : ℂ → ℂ → ℂ) (γ : ℝ → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hi : Integrable (fredholmIntegrand (contourFredholmKernel K γ) m)
      (Measure.pi (fun _ : Fin m => volume.restrict (Icc (-R) R)))) :
    Integrable (fredholmIntegrand (contourFredholmKernel K (fun s => γ (2 * R * s - R))) m)
      (Measure.pi (fun _ : Fin m => volume.restrict (Icc 0 1))) ∧
    (∫ x, fredholmIntegrand (contourFredholmKernel K (fun s => γ (2 * R * s - R))) m x
      ∂(Measure.pi fun _ : Fin m => volume.restrict (Icc 0 1))) =
    ∫ x, fredholmIntegrand (contourFredholmKernel K γ) m x
      ∂(Measure.pi fun _ : Fin m => volume.restrict (Icc (-R) R)) := by
  let p (t : ℝ) := 2 * R * t - R
  have hp (t : ℝ) : HasDerivAt p (2 * R) t := by
    simpa only [p, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * R)).sub_const R
  have hp' (t : ℝ) : deriv p t = 2 * R := (hp t).deriv
  have hmono : StrictMono p := by
    intro x y hxy
    dsimp [p]
    linarith only [mul_lt_mul_of_pos_left hxy (show 0 < 2 * R by positivity)]
  have hsub := bcf_integral_pi_chart (fredholmIntegrand (contourFredholmKernel K γ) m)
    p (Icc 0 1) measurableSet_Icc hmono.injective.injOn
    (fun t _ => (hp' t).symm ▸ (hp t).hasDerivWithinAt)
    (fun t _ => hp' t ▸ by positivity)
    (by rw [affine_cutoff_image hR]; exact hi)
  have he (x : Fin m → ℝ) :
      fredholmIntegrand (contourFredholmKernel K (fun s => γ (p s))) m x =
        (∏ i, deriv p (x i)) •
          fredholmIntegrand (contourFredholmKernel K γ) m (fun i => p (x i)) := by
    simp_rw [hp', Complex.real_smul, Complex.ofReal_prod]
    unfold fredholmIntegrand
    rw [mul_comm]
    convert bcf_det_weight_rows (Matrix.of fun i j => contourFredholmKernel K γ (p (x i)) (p (x j)))
      (fun _ => ((2 * R : ℝ) : ℂ)) using 2
    ext i j
    simp only [Matrix.of_apply, contourFredholmKernel, p, deriv_affine_cutoff, Complex.real_smul]
    ring
  dsimp only at hsub
  simp_rw [← he] at hsub
  have hpi : p '' Icc 0 1 = Icc (-R) R := affine_cutoff_image hR
  rw [hpi] at hsub
  exact hsub

private theorem cutoff_smooth (θ : Ici (1 : ℝ)) {R : ℝ} (hR : 0 < R)
    (a : ℝ) (ha : a ∈ Icc 0 1) :
    let γ (t : ℝ) := bcfSteepChartHomotopy θ a (2 * R * t - R)
    ContinuousOn γ (Icc 0 1) ∧
      ∃ (n : ℕ) (b : Fin (n + 2) → ℝ), StrictMono b ∧ b 0 = 0 ∧
        b (Fin.last (n + 1)) = 1 ∧ ∀ i : Fin (n + 1),
          ContDiffOn ℝ 1 γ (Icc (b i.castSucc) (b i.succ)) := by
  intro γ
  obtain ⟨n, b, hb, h₀, h₁, hc, hs⟩ := bcf_steep_chart_data θ (-R) R (by linarith only [hR])
  let p (t : ℝ) := 2 * R * t - R
  let q (i : Fin (n + 2)) := (b i + R) / (2 * R)
  have hp : ContDiff ℝ 1 p := by dsimp [p]; fun_prop
  have hpq (i : Fin (n + 2)) : p (q i) = b i := by
    dsimp only [p, q]
    field_simp [hR.ne']
    ring
  have hq : StrictMono q := by
    intro i j hij
    exact div_lt_div_of_pos_right (add_lt_add_left (hb hij) R) (by positivity)
  refine ⟨((hc a ha).comp hp.continuous).continuousOn, n, q, hq, ?_, ?_, ?_⟩
  · simp [q, h₀]
  · dsimp only [q]
    rw [h₁, ← two_mul, div_self (by positivity)]
  · intro i
    refine (hs a ha i).comp hp.contDiffOn ?_
    intro s hs
    have hmono : Monotone p := fun x y hxy =>
      sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (by positivity)) _
    exact ⟨hpq _ ▸ hmono hs.1, hpq _ ▸ hmono hs.2⟩

private theorem adjacent_endpoint_bound {m : ℕ} (θ : Ici (1 : ℝ)) (K : ℂ → ℂ → ℂ)
    {ρ C c M R a b D : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hR : 0 < R) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hD : 0 ≤ D)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, ‖deriv (bcfSteepChartHomotopy θ t) r‖ ≤ M)
    (hclose : ∀ r ∈ Icc (-R) R,
      dist (bcfSteepChartHomotopy θ b r) (bcfSteepChartHomotopy θ a r) < ρ / 2)
    (hlen : ∀ r ∈ ({-R, R} : Set ℝ),
      dist (bcfSteepChartHomotopy θ b r) (bcfSteepChartHomotopy θ a r) ≤ D)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fredholmIntegrand (contourFredholmKernel K (bcfSteepChartHomotopy θ t)) (m + 1))
        (Measure.pi fun _ : Fin (m + 1) => volume.restrict (Icc (-R) R)))
    (hcont : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2)
      ((⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ) ×ˢ
        (⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ)))
    (han : ∀ p ∈ (⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ) ×ˢ
        (⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ), ∀ d : ℂ × ℂ,
      DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0)
    (hrow : ∀ r v w, v ∈ Metric.ball (bcfSteepChartHomotopy θ a r) ρ →
      w ∈ (⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ) → ‖K v w‖ ≤ C * Real.exp (-c * |r|)) :
    let μ := Measure.pi (fun _ : Fin (m + 1) => volume.restrict (Icc (-R) R))
    let F t := fredholmIntegrand (contourFredholmKernel K (bcfSteepChartHomotopy θ t)) (m + 1)
    let E := ∫ t : ℝ, Real.exp (-c * |t|)
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) ∧
      ‖(∫ x, F b x ∂μ) - ∫ x, F a x ∂μ‖ ≤
        ‖normFactor⁻¹‖ ^ (m + 1) * ((m + 1 : ℕ) * 2) *
          ((Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * (C * (M * E)) ^ m * C) *
          (Real.exp (-c * R) * D) := by
  classical
  intro μ F E
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  let U := ⋃ r, Metric.ball (bcfSteepChartHomotopy θ a r) ρ
  let p (s : ℝ) := 2 * R * s - R
  let A (e : Bool) : ℝ := if e then b else a
  let γ (e : Bool) := fun s => bcfSteepChartHomotopy θ (A e) (p s)
  have hA (e : Bool) : A e ∈ Icc 0 1 := by cases e <;> assumption
  have hp {s : ℝ} (hs : s ∈ Icc 0 1) : p s ∈ Icc (-R) R :=
    affine_cutoff_image hR ▸ mem_image_of_mem p hs
  have hγ (e : Bool) := cutoff_smooth θ hR (A e) (hA e)
  have hclose' (s : ℝ) (hs : s ∈ Icc 0 1) :
      dist (γ true s) (γ false s) < ρ / 2 := hclose (p s) (hp hs)
  have hc₀ (s : ℝ) : γ false s ∈ Metric.ball (bcfSteepChartHomotopy θ a (p s)) ρ :=
    Metric.mem_ball_self hρ
  have hc₁ (s : ℝ) (hs : s ∈ Icc 0 1) :
      γ true s ∈ Metric.ball (bcfSteepChartHomotopy θ a (p s)) ρ :=
    (hclose' s hs).trans (by linarith only [hρ])
  -- Keep the mixed rows and each affine connector in the tube of the earlier contour.
  obtain ⟨_, _, heq⟩ := fredholm_open_contour_coefficient_sub (m := m) K γ (U := U)
    (fun e => (hγ e).1) (fun e => (hγ e).2) (ρ / 2) (half_pos hρ)
    (fun s _ => by
      rw [show 2 * (ρ / 2) = ρ by ring]
      exact subset_iUnion (fun r => Metric.ball (bcfSteepChartHomotopy θ a r) ρ) (p s))
    hclose' hcont han
  let B (i : Fin (m + 1)) (e : Bool) :=
    let q : ℝ := if e then 1 else 0
    Function.update (fun j : Fin (m + 1) => γ (decide (j.val < i.val))) i
      (AffineMap.lineMap (γ false q) (γ true q) : ℝ → ℂ)
  let H (i : Fin (m + 1)) (e : Bool) (x : Fin (m + 1) → ℝ) :=
    fredholmIntegrand K (m + 1) (fun j => B i e j (x j)) * ∏ j, deriv (B i e j) (x j)
  have heq' : (∫ x, F b x ∂μ) - (∫ x, F a x ∂μ) = normFactor⁻¹ ^ (m + 1) *
      ∑ i, ((∫ x, H i true x ∂(Measure.pi fun _ => ν)) -
        ∫ x, H i false x ∂(Measure.pi fun _ => ν)) := by
    have hcoeff (e : Bool) : (∫ x, fredholmIntegrand (contourFredholmKernel K (γ e)) (m + 1) x
        ∂(Measure.pi fun _ => ν)) = ∫ x, F (A e) x ∂μ :=
      (affine_cutoff_coefficient K (bcfSteepChartHomotopy θ (A e)) hR (hi _ (hA e))).2
    change (∫ x, F (A true) x ∂μ) - (∫ x, F (A false) x ∂μ) = _
    rw [← hcoeff true, ← hcoeff false]
    exact heq
  let g (x : ℝ) := Real.exp (-c * |x|)
  have hg : Integrable g := integrable_exp_neg_mul_abs c hc
  let Q := (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
  have hbound (i : Fin (m + 1)) (e : Bool) :
      ‖∫ x, H i e x ∂(Measure.pi fun _ => ν)‖ ≤ Q * (C * (M * E)) ^ m * C * (g R * D) := by
    let q : ℝ := if e then 1 else 0
    have hq : q ∈ Icc 0 1 := by cases e <;> simp [q]
    have hqR : p q ∈ ({-R, R} : Set ℝ) := by
      cases e
      · exact mem_insert_iff.mpr (Or.inl (by simp [p, q]))
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (by dsimp [p, q]; ring))
    have hrad : |p q| = R := by
      rcases mem_insert_iff.mp hqR with h | h
      · rw [h, abs_neg, abs_of_pos hR]
      · rw [mem_singleton_iff.mp h, abs_of_pos hR]
    let w (j : Fin (m + 1)) (s : ℝ) :=
      if j = i then C * (g R * D) else C * (M * ((2 * R) • g (p s)))
    have hpa (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt p (2 * R) (Icc 0 1) x := by
      apply HasDerivAt.hasDerivWithinAt
      simpa only [p, id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 * R)).sub_const R
    have hpi : InjOn p (Icc 0 1) := fun x _ y _ h => by
      dsimp [p] at h
      exact mul_left_cancel₀ (by positivity : (2 * R : ℝ) ≠ 0) (by linarith only [h])
    have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hpa hpi g
    have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hpa hpi g
    have hpos : 0 < 2 * R := by positivity
    have him : p '' Icc 0 1 = Icc (-R) R := affine_cutoff_image hR
    rw [him] at hI he
    simp only [abs_of_pos hpos] at hI he
    have hgcomp : Integrable (fun s => (2 * R) • g (p s)) ν := hI.mp hg.integrableOn
    have hw (j : Fin (m + 1)) : Integrable (w j) ν := by
      by_cases hj : j = i
      · simpa only [w, ite_eq_left hj] using (integrable_const (μ := ν) (C * (g R * D)))
      · simpa only [w, ite_eq_right hj] using (hgcomp.const_mul M).const_mul C
    have hwint (j : Fin (m + 1)) :
        (∫ s, w j s ∂ν) ≤ if j = i then C * (g R * D) else C * (M * E) := by
      by_cases hj : j = i
      · simp [w, hj, ν, Real.volume_real_Icc_of_le zero_le_one]
      · simp only [w, ite_eq_right hj, integral_const_mul, ν, ← he]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg (Eventually.of_forall fun _ => Real.exp_nonneg _)) hM.le) hC.le
    have hwp (j : Fin (m + 1)) (s : ℝ) : 0 ≤ w j s := by dsimp [w, g]; split_ifs <;> positivity
    have hdom : ∀ᵐ x : Fin (m + 1) → ℝ ∂(Measure.pi fun _ => ν),
        ‖H i e x‖ ≤ Q * ∏ j, w j (x j) := by
      have hx : ∀ᵐ x : Fin (m + 1) → ℝ ∂(Measure.pi fun _ => ν), ∀ j, x j ∈ Icc 0 1 :=
        eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually
          (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hx] with x hx
      have hpoint (j : Fin (m + 1)) : B i e j (x j) ∈ U := by
        by_cases hj : j = i
        · subst j
          apply mem_iUnion.mpr ⟨p q, ?_⟩
          have hBi : B i e i = (AffineMap.lineMap (γ false q) (γ true q) : ℝ → ℂ) :=
            Function.update_self i _ _
          rw [hBi]
          exact (convex_ball _ _).segment_subset (hc₀ q) (hc₁ q hq)
            (lineMap_mem_segment ℝ _ _ (hx i))
        · apply mem_iUnion.mpr ⟨p (x j), ?_⟩
          have hBj : B i e j = γ (decide (j.val < i.val)) := Function.update_of_ne hj _ _
          rw [hBj]
          cases decide (j.val < i.val)
          · exact hc₀ (x j)
          · exact hc₁ (x j) (hx j)
      dsimp only [H, fredholmIntegrand]
      rw [← bcf_det_weight_rows]
      refine bcf_norm_det_le_of_row_bound (Matrix.of fun j k =>
        K (B i e j (x j)) (B i e k (x k)) * deriv (B i e j) (x j)) (fun j => w j (x j)) ?_
      intro j k
      rw [Matrix.of_apply, norm_mul]
      by_cases hj : j = i
      · subst j
        have hBi : B i e i = (AffineMap.lineMap (γ false q) (γ true q) : ℝ → ℂ) :=
          Function.update_self i _ _
        have hd : ‖deriv (B i e i) (x i)‖ ≤ D := by
          rw [hBi, (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ) (a := γ false q)
            (b := γ true q) (x := x i)).deriv]
          change ‖bcfSteepChartHomotopy θ b (p q) - bcfSteepChartHomotopy θ a (p q)‖ ≤ D
          simpa only [dist_eq_norm] using hlen (p q) hqR
        have hmem : B i e i (x i) ∈ Metric.ball (bcfSteepChartHomotopy θ a (p q)) ρ := by
          rw [hBi]
          exact (convex_ball _ _).segment_subset (hc₀ q) (hc₁ q hq)
            (lineMap_mem_segment ℝ _ _ (hx i))
        have hrowi := hrow (p q) _ _ hmem (hpoint k)
        rw [hrad] at hrowi
        simpa only [w, ite_eq_left rfl, g, abs_of_pos hR, ← mul_assoc] using
          mul_le_mul hrowi hd (norm_nonneg _) (by positivity)
      · have hBj : B i e j = γ (decide (j.val < i.val)) := Function.update_of_ne hj _ _
        have hd : ‖deriv (B i e j) (x j)‖ ≤ 2 * R * M := by
          rw [hBj]
          change ‖deriv (fun s => bcfSteepChartHomotopy θ (A _) (2 * R * s - R)) (x j)‖ ≤ _
          rw [deriv_affine_cutoff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * R)]
          exact mul_le_mul_of_nonneg_left (hspeed _ (hA _) _) (by positivity)
        have hmem : B i e j (x j) ∈ Metric.ball (bcfSteepChartHomotopy θ a (p (x j))) ρ := by
          rw [hBj]
          cases decide (j.val < i.val)
          · exact hc₀ (x j)
          · exact hc₁ (x j) (hx j)
        refine (mul_le_mul (hrow _ _ _ hmem (hpoint k)) hd (norm_nonneg _) (by positivity)).trans_eq ?_
        simp only [w, ite_eq_right hj, g, smul_eq_mul]
        ring
    have hmaj := (Integrable.fintype_prod hw).const_mul Q
    -- Integrating the product majorant leaves one endpoint weight and m ordinary masses.
    calc
      _ ≤ ∫ x : Fin (m + 1) → ℝ, Q * ∏ j, w j (x j) ∂(Measure.pi fun _ => ν) :=
        norm_integral_le_of_norm_le hmaj hdom
      _ ≤ Q * ((C * (M * E)) ^ m * (C * (g R * D))) := by
        rw [integral_const_mul, integral_fintype_prod_eq_prod]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.prod_le_prod₀ (fun j _ => integral_nonneg (hwp j)) (fun j _ => hwint j)).trans_eq ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        rw [Finset.prod_congr rfl (g := fun _ => C * (M * E)) (fun j hj =>
          ite_eq_right (Finset.ne_of_mem_erase hj))]
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ite_true]
      _ = _ := by ring
  rw [heq', norm_mul, norm_pow]
  have hsum : ‖∑ i : Fin (m + 1), ((∫ x, H i true x ∂(Measure.pi fun _ => ν)) -
      (∫ x, H i false x ∂(Measure.pi fun _ => ν)))‖ ≤
      (m + 1 : ℝ) * (2 * (Q * (C * (M * E)) ^ m * C * (g R * D))) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (m + 1), 2 * (Q * (C * (M * E)) ^ m * C * (g R * D)) :=
        Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans (by
          linarith only [hbound i true, hbound i false])
      _ = _ := by simp
  refine ⟨hg, (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_⟩
  dsimp only [Q, g]
  rw [abs_of_pos hR]
  push_cast
  ring


private theorem homotopy_coefficients_limit (θ : Ici (1 : ℝ)) (K : ℂ → ℂ → ℂ)
    {ρ C c : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hc : 0 < c)
    (hmixed : ∀ a ∈ Icc (0 : ℝ) 1,
      let γ := bcfSteepChartHomotopy θ a
      let U := ⋃ r, Metric.ball (γ r) ρ
      ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) ∧
      (∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
        DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0) ∧
      ∀ r v w, v ∈ Metric.ball (γ r) ρ → w ∈ U → ‖K v w‖ ≤ C * Real.exp (-c * |r|)) :
    ∀ m : ℕ,
      let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
      let F := fredholmIntegrand (contourFredholmKernel K (bcfSteepChartHomotopy θ 1)) m
      let G := fredholmIntegrand (contourFredholmKernel K (bcfSteepChartHomotopy θ 0)) m
      Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  let γ := bcfSteepChartHomotopy θ
  let U (a : ℝ) := ⋃ r, Metric.ball (γ a r) ρ
  have hin (a r : ℝ) : γ a r ∈ U a := mem_iUnion.mpr ⟨r, Metric.mem_ball_self hρ⟩
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hcont a ha := (hmixed a ha).1
  have han a ha := (hmixed a ha).2.1
  have hrow a ha := (hmixed a ha).2.2
  obtain ⟨M, hM, hspeed⟩ := homotopy_chart_speed θ
  have hg := integrable_exp_neg_mul_abs c hc
  -- The complete contours share the same exponential row bound after inserting the tangents.
  let g (x : ℝ) := (C * M * ‖normFactor⁻¹‖) * Real.exp (-c * |x|)
  have hbound (a : ℝ) (ha : a ∈ Icc 0 1) (x y : ℝ) :
      ‖contourFredholmKernel K (γ a) x y‖ ≤ g x := by
    rw [contourFredholmKernel, div_eq_mul_inv, norm_mul, norm_mul]
    have hr := hrow a ha x (γ a x) (γ a y) (Metric.mem_ball_self hρ) (hin a y)
    calc
      _ ≤ C * Real.exp (-c * |x|) * M * ‖normFactor⁻¹‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hr (hspeed a ha x) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = _ := by dsimp only [g]; ring
  obtain ⟨_, _, _, _, _, hct, _⟩ := bcf_steep_chart_data θ 0 1 zero_lt_one
  have hseries (a : ℝ) (ha : a ∈ Icc 0 1) : FredholmSeries volume (contourFredholmKernel K (γ a)) := by
    have hγcont : Continuous (γ a) := hct a ha
    have hbase : Continuous (fun p : ℝ × ℝ => K (γ a p.1) (γ a p.2)) :=
      continuousOn_univ.mp ((hcont a ha).comp
        ((hγcont.comp continuous_fst).prodMk (hγcont.comp continuous_snd)).continuousOn
        (fun p _ => ⟨hin a p.1, hin a p.2⟩))
    exact fredholm_series_of_row_bound _ _
      ((hbase.measurable.mul ((measurable_deriv _).comp measurable_fst)).div_const _)
      g (hg.const_mul _) (hbound a ha)
  intro m μ F G
  refine ⟨(hseries 1 hOne).integrable m, (hseries 0 hZero).integrable m, ?_⟩
  cases m with
  | zero => simp [F, G, fredholmIntegrand]
  | succ m =>
    let Fₐ (a : ℝ) := fredholmIntegrand (contourFredholmKernel K (γ a)) (m + 1)
    let J (R a : ℝ) := ∫ x, Fₐ a x ∂(Measure.pi fun _ : Fin (m + 1) => volume.restrict (Icc (-R) R))
    let E := ∫ t : ℝ, Real.exp (-c * |t|)
    let P := ‖normFactor⁻¹‖ ^ (m + 1) * ((m + 1 : ℕ) * 2) *
      ((Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * (C * (M * E)) ^ m * C)
    obtain ⟨B, hB, R₀, hR₀, hlen⟩ := bcf_homotopy_connector_bound θ
    -- A compact cutoff allows a uniform subdivision even though the whole contours
    -- separate farther apart as the cutoff increases.
    have hcut (R : ℝ) (hR : R₀ ≤ R) : ‖J R 1 - J R 0‖ ≤
        P * (Real.exp (-c * R) * (B * (1 + R))) := by
      have hRpos := hR₀.trans_le hR
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hct 1 hOne).sub (hct 0 hZero)).continuousOn (s := Icc (-R) R)
      let D₀ := max D 0
      obtain ⟨n, hn⟩ := exists_nat_gt (1 + 2 * D₀ / ρ)
      have hnpos : 0 < (n : ℝ) := by
        have : 0 ≤ 2 * D₀ / ρ := by dsimp only [D₀]; positivity
        linarith only [hn, this]
      let a (j : ℕ) := (j : ℝ) / n
      have ha (j : ℕ) (hj : j ≤ n) : a j ∈ Icc 0 1 :=
        ⟨by dsimp [a]; positivity, (div_le_one hnpos).mpr (by exact_mod_cast hj)⟩
      have hstep (j : ℕ) (hj : j < n) : |a (j + 1) - a j| = 1 / n := by
        simp only [a, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left,
          abs_of_pos (one_div_pos.mpr hnpos)]
      have hdiff (a b r : ℝ) : dist (γ b r) (γ a r) =
          |b - a| * ‖γ 1 r - γ 0 r‖ := by
        rw [dist_eq_norm]
        have he : γ b r - γ a r = ((b - a : ℝ) : ℂ) * (γ 1 r - γ 0 r) := by
          simp only [γ, bcfSteepChartHomotopy, Complex.ofReal_sub, Complex.ofReal_one,
            Complex.ofReal_zero, sub_zero, sub_self, zero_mul, one_mul, add_zero, zero_add]
          ring
        rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hinc (j : ℕ) (hj : j ∈ Finset.range n) :
          ‖J R (a (j + 1)) - J R (a j)‖ ≤ P * (Real.exp (-c * R) * (B * (1 + R) / n)) := by
        have hj' := Finset.mem_range.mp hj
        have hac := ha j hj'.le
        refine (adjacent_endpoint_bound θ K hρ hC hc hM hRpos hac
          (ha (j + 1) (Nat.succ_le_of_lt hj')) (by positivity) hspeed ?_ ?_ ?_
          (hcont _ hac) (han _ hac) (hrow _ hac)).2
        · intro r hr
          rw [hdiff, hstep j hj']
          calc
            _ ≤ 1 / n * D₀ := mul_le_mul_of_nonneg_left ((hD r hr).trans (le_max_left _ _)) (by positivity)
            _ < ρ / 2 := by
              have ht : 2 * D₀ < ρ * n := by
                have hd := (div_lt_iff₀ hρ).mp (show 2 * D₀ / ρ < n by linarith only [hn])
                linarith only [hd]
              rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hnpos]
              nlinarith only [ht]
        · intro r hr
          simpa only [hstep j hj', mul_one_div] using hlen R hR (a j) (a (j + 1)) r hr
        · intro t ht
          rw [← Measure.restrict_pi_pi]
          exact ((hseries t ht).integrable _).mono_measure Measure.restrict_le_self
      have htel : ∑ j ∈ Finset.range n, (J R (a (j + 1)) - J R (a j)) = J R 1 - J R 0 := by
        rw [Finset.sum_range_sub (fun j => J R (a j)), show a n = 1 by dsimp [a]; exact div_self hnpos.ne',
          show a 0 = 0 by simp [a]]
      rw [← htel]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hinc).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hnpos.ne']
    -- The number of subdivision intervals cancels before the cutoff tends to infinity.
    have hExp : Tendsto (fun R : ℝ => Real.exp (-c * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    have hPoly : Tendsto (fun R : ℝ => R * Real.exp (-c * R)) atTop (𝓝 0) := by
      have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)
      convert he.const_mul c⁻¹ using 1
      · ext R
        simp only [Function.comp_apply, id_eq, pow_one]
        field_simp [hc.ne']
      · simp
    have hsmall : Tendsto (fun R : ℝ => P * (Real.exp (-c * R) * (B * (1 + R)))) atTop (𝓝 0) := by
      convert (hExp.add hPoly).const_mul (P * B) using 1
      · ext R
        ring
      · simp
    have hz := squeeze_zero_norm' ((eventually_ge_atTop R₀).mono hcut) hsmall
    -- The determinant majorant is a product of the full-contour row envelopes.
    have hlim₁ := bcf_cutoff_coefficients_tendsto _ g (hg.const_mul _) (hbound 1 hOne)
      ((hseries 1 hOne).integrable (m + 1))
    have hlim₀ := bcf_cutoff_coefficients_tendsto _ g (hg.const_mul _) (hbound 0 hZero)
      ((hseries 0 hZero).integrable (m + 1))
    have hlim : Tendsto (fun R => J R 1 - J R 0) atTop
        (𝓝 ((∫ x, Fₐ 1 x ∂μ) - ∫ x, Fₐ 0 x ∂μ)) := hlim₁.sub hlim₀
    have he := sub_eq_zero.mp (tendsto_nhds_unique hlim hz)
    exact he

/-- BCF `TWprop1` and Astra §6. The signed endpoint terms vanish after
telescoping in each coefficient. The strip separation from
`bcf_homotopy_kernel_row_bound_with_gap` is retained for the endpoint detour. -/
theorem bcf_fredholm_coefficients_homotopy_with_gap (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8),
      (∀ (r r' : ℝ) (s : ℂ), 1 / 2 ≤ s.re → |s.im| ≤ δ →
        bcfSteepChart θ r + s - bcfSteepChart θ r' ≠ 0) ∧
      ∃ h : ∀ r r', Integrable (bcfHomotopyIntegrand N τ u θ δ
        (bcfSteepChart θ r) (bcfSteepChart θ r')),
      ∃ hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'),
        let U := range (bcfSteepChart θ)
        let K := bcfHomotopyKernel N τ u θ δ U (by
          rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
          exact h r r')
        ∀ m : ℕ,
          let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
          let F := fredholmIntegrand (contourFredholmKernel K (bcfSteepChart θ)) m
          let G := fredholmIntegrand (bcfOcyKernel N τ u hC) m
          Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  -- Use the same inner detour on every member of the homotopy.
  obtain ⟨δ, hδ, ρ, hρ, C, hC₀, c, hc, hmixed⟩ :=
    bcf_homotopy_kernel_row_bound_with_gap N τ u θ
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hγ : bcfSteepChartHomotopy θ 1 = bcfSteepChart θ := by
    funext r
    simp [bcfSteepChartHomotopy]
  obtain ⟨hgap, H, _⟩ := hmixed 1 hOne
  -- At the steep endpoint the tube estimate applies at the centers.
  have hstrip (r r' : ℝ) (s : ℂ) (hs : 1 / 2 ≤ s.re) (hi : |s.im| ≤ δ) :
      bcfSteepChart θ r + s - bcfSteepChart θ r' ≠ 0 := by
    rw [hγ] at hgap
    exact norm_pos_iff.mp (hρ.trans_le (hgap r r' _ _
      (by simpa only [sub_self, norm_zero] using hρ.le)
      (by simpa only [sub_self, norm_zero] using hρ.le) s hs hi))
  have h (r r' : ℝ) : Integrable (bcfHomotopyIntegrand N τ u θ δ
      (bcfSteepChart θ r) (bcfSteepChart θ r')) := by
    rw [← hγ]
    exact H _ (mem_iUnion.mpr ⟨r, Metric.mem_ball_self hρ⟩)
      _ (mem_iUnion.mpr ⟨r', Metric.mem_ball_self hρ⟩)
  let hC := bcf_ocy_integrand_integrable N τ u
  refine ⟨δ, hδ, hstrip, h, hC, ?_⟩
  intro V K m μ F G
  have hdeform := homotopy_coefficients_limit θ K hρ hC₀ hc
    (fun a ha => by obtain ⟨_, hm⟩ := (hmixed a ha).2; exact hm) m
  -- Identify the initial coefficient using the original real contour parameter.
  obtain ⟨_, hiG, hinit⟩ :=
    bcf_initial_chart_coefficient N τ u θ δ hδ hC V
      (by rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩; exact h r r') (bcf_steep_chart_lipschitz θ) m
  rw [hγ] at hdeform
  exact ⟨hdeform.1, hiG, hdeform.2.2.trans hinit⟩

/-- BCF `TWprop1` and Astra §6. The signed endpoint terms vanish after
telescoping in each coefficient, giving equality at the two full contours. -/
theorem bcf_fredholm_coefficients_homotopy (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8),
      ∃ h : ∀ r r', Integrable (bcfHomotopyIntegrand N τ u θ δ
        (bcfSteepChart θ r) (bcfSteepChart θ r')),
      ∃ hC : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'),
        let U := range (bcfSteepChart θ)
        let K := bcfHomotopyKernel N τ u θ δ U (by
          rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
          exact h r r')
        ∀ m : ℕ,
          let μ := Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
          let F := fredholmIntegrand (contourFredholmKernel K (bcfSteepChart θ)) m
          let G := fredholmIntegrand (bcfOcyKernel N τ u hC) m
          Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  obtain ⟨δ, hδ, _, h⟩ := bcf_fredholm_coefficients_homotopy_with_gap N τ u θ
  exact ⟨δ, hδ, h⟩

end
end KPZErgodicity.GridTail
