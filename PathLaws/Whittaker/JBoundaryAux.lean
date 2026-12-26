module

public import PathLaws.Whittaker.JWeighted
public import PathLaws.Whittaker.GustafsonShiftAux
public import PathLaws.Whittaker.GammaRatio
public import PathLaws.Whittaker.GustafsonAux
public import PathLaws.Whittaker.BoundaryFourierTail
public import PathLaws.Whittaker.JBeta
import all PathLaws.Whittaker.CauchyFull
import all PathLaws.Whittaker.BarnesFirst
import all PathLaws.Whittaker.JBeta
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.OCY
open scoped BigOperators Topology ContDiff

namespace PathLaws.Whittaker

noncomputable section

private theorem sum_upper_gaps (N : ℕ) (w : TodaState (N + 1)) :
    (∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |w k - w j|) ≤
      (N + 1 : ℝ) * ∑ j, |w j| := by
  classical
  calc
    _ ≤ ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), (|w j| + |w k|) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => abs_sub_comm (w k) (w j) ▸ abs_sub _ _
    _ = ∑ j, ∑ k, ((if j < k then |w j| else 0) + (if k < j then |w j| else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      rw [Finset.sum_comm (f := fun j k => if j < k then |w k| else 0)]
    _ = ∑ j, ∑ k ∈ Finset.univ.erase j, |w j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.filter_ne', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_trichotomy j k with h | rfl | h
      · simp [h, h.asymm, h.ne']
      · simp
      · simp [h, h.asymm, h.ne]
    _ = _ := by
      simp [Finset.card_erase_of_mem, Finset.mem_univ, nsmul_eq_mul, Finset.mul_sum]

private theorem rho_j_exp_bound (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > 0, ∀ w : TodaState (N + 1),
      rho w ≤ D * Real.exp (((Real.pi + δ) * (N + 1 : ℝ)) * ∑ j, |w j|) := by
  obtain ⟨D, hD, hpair⟩ := GustafsonShiftAux.pair_bounds hδ
  let C := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  have hp (x : ℝ) : GustafsonShiftAux.pairFactor ((x : ℂ) * Complex.I) =
      (GustafsonAux.gap x : ℂ) := by
    simp only [GustafsonShiftAux.pairFactor, GustafsonShiftAux.sineFactor,
      GustafsonAux.gap, Complex.ofReal_div, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    linear_combination (-(x : ℂ) * (Real.sinh (Real.pi * x) : ℂ) / (Real.pi : ℂ)) *
      Complex.I_mul_I
  refine ⟨(C ^ (N + 2)) ^ (N + 2), by positivity, fun w => ?_⟩
  -- Reflection bounds each pair by an exponential in its gap.
  calc
    rho w ≤ ∏ j, ∏ k ∈ Finset.univ.filter (j < ·),
        C * Real.exp ((Real.pi + δ) * |w k - w j|) := by
      unfold rho
      refine Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun k _ =>
        GustafsonAux.gap_nonneg (w k - w j)) fun j _ => ?_
      refine Finset.prod_le_prod₀ (fun k _ => GustafsonAux.gap_nonneg (w k - w j)) fun k _ => ?_
      have h := (hpair (((w k - w j : ℝ) : ℂ) * Complex.I) (by simp [Complex.mul_re])).1
      rw [hp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (GustafsonAux.gap_nonneg _)] at h
      simp only [Complex.mul_I_im, Complex.ofReal_re] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    _ ≤ (C ^ (N + 2)) ^ (N + 2) *
        Real.exp ((Real.pi + δ) * ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |w k - w j|) := by
      rw [show Real.exp ((Real.pi + δ) * ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |w k - w j|) =
        ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), Real.exp ((Real.pi + δ) * |w k - w j|) by
          simp only [Finset.mul_sum, Real.exp_sum]]
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ =>
        Finset.prod_nonneg fun k _ => Real.exp_nonneg _)
      rw [← show (∏ _j : Fin (N + 2), C ^ (N + 2)) = (C ^ (N + 2)) ^ (N + 2) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      exact pow_le_pow_right₀ hC ((Finset.card_filter_le _ _).trans_eq (by simp))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_upper_gaps N w) (by positivity)))
        (by positivity)

private theorem j_weight_decay (N : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ D > 0, ∃ k : ℕ, ∀ w,
      jWeight N L hL w ≤ D * (1 + ‖w‖)^k * Real.exp (-Real.pi * ∑ j, |w j|) := by
  obtain ⟨A, m, hA, hΓ⟩ := gamma_strip L L hL 0
  have hΓL : Complex.Gamma (L : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa)
  let D := (A / ‖Complex.Gamma (L : ℂ)‖)^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D ^ (N + 2), by positivity, (2 * m) * (N + 2), fun w => ?_⟩
  have hentry (j : Fin (N + 2)) :
      (‖Complex.Gamma ((L : ℂ) + Complex.I * w j)‖ / ‖Complex.Gamma (L : ℂ)‖)^2 ≤
        D * ((1 + ‖w‖)^(2 * m) * Real.exp (-Real.pi * |w j|)) := by
    have hg := hΓ ((L : ℂ) + Complex.I * w j) (by simp) (by simp)
    simp only [iteratedDeriv_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at hg
    have hcoord : |w j| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
    have hb : ‖Complex.Gamma ((L : ℂ) + Complex.I * w j)‖ ≤
        A * (1 + ‖w‖)^m * Real.exp (-Real.pi * |w j| / 2) := by
      refine hg.trans ?_
      gcongr
    calc
      _ ≤ ((A * (1 + ‖w‖)^m * Real.exp (-Real.pi * |w j| / 2)) /
          ‖Complex.Gamma (L : ℂ)‖)^2 := by gcongr
      _ = _ := by
        dsimp [D]
        rw [mul_comm 2 m, pow_mul, div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
        norm_num
        rw [show 2 * (-(Real.pi * |w j|) / 2) = -(Real.pi * |w j|) by ring]
        ring
  calc
    jWeight N L hL w ≤ ∏ j : Fin (N + 2),
        D * ((1 + ‖w‖)^(2 * m) * Real.exp (-Real.pi * |w j|)) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => hentry j
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, ← Real.exp_sum, ← Finset.mul_sum]
      ring

/-- The fixed cutoff makes the square of the Astra (24) majorant integrable against
Sklyanin measure, as required in the regulator limit of Astra (25). -/
theorem integrable_j_weighted_test_majorant (N : ℕ) (L C : ℝ) (hL : 0 < L) (M : ℕ) :
    Integrable (fun w : TodaState (N + 1) =>
      jWeight N L hL w *
        (C * (1 + ‖w‖)^M * Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ j, |w j|) / 2))^2)
      (sklyaninMeasure (N + 1)) := by
  let δ := Real.pi / (2 * (N + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let q : ℝ := (N + 2).factorial * (2 * Real.pi)^(N + 2)
  have hq : 0 < q := by dsimp [q]; positivity
  let density (w : TodaState (N + 1)) := rho w / q
  have hρ : Continuous (fun w : TodaState (N + 1) => rho w) := by unfold rho; fun_prop
  have hd : Measurable (fun w => ENNReal.ofReal (density w)) :=
    ENNReal.measurable_ofReal.comp (hρ.div_const q).measurable
  have hd₀ (w : TodaState (N + 1)) : 0 ≤ density w :=
    div_nonneg (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ =>
      GustafsonAux.gap_nonneg (w k - w j)) hq.le
  -- Move the paired spectral density into the Lebesgue integrand.
  have hμ : sklyaninMeasure (N + 1) = volume.withDensity (fun w => ENNReal.ofReal (density w)) := by
    unfold sklyaninMeasure
    simp only [sklyanin_density_pair, Complex.ofReal_re, density, q]
  rw [hμ, integrable_withDensity_iff_integrable_smul' hd (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hd₀ _), smul_eq_mul]
  obtain ⟨D, hD, hρbound⟩ := rho_j_exp_bound N hδ
  obtain ⟨E, hE, k, hW⟩ := j_weight_decay N L hL
  let A := D / q * E * C^2
  have hint := (PathLaws.Analysis.integrable_pow_mul_exp_sum (n := N + 2) (k + 2 * M)
    (half_pos Real.pi_pos)).const_mul A
  refine hint.mono' ?_ (Eventually.of_forall fun w => ?_)
  · have hΓ : Continuous (fun x : ℝ => Complex.Gamma ((L : ℂ) + Complex.I * x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      refine (Complex.differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp
        (by fun_prop)
      have h := congrArg Complex.re hn
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
        Complex.neg_re, Complex.natCast_re] at h
      linarith only [h, hL, Nat.cast_nonneg (α := ℝ) n]
    have hWc : Continuous (jWeight N L hL) := by
      unfold jWeight
      exact continuous_finsetProd _ fun j _ =>
        (((hΓ.comp (continuous_apply j)).norm).div_const _).pow 2
    exact Continuous.aestronglyMeasurable (by dsimp only [density]; fun_prop)
  · have hw₀ : 0 ≤ jWeight N L hL w := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hsum : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd₀ w) (mul_nonneg hw₀ (sq_nonneg _)))]
    -- The cutoff supplies one further full exponential after (24) cancels the density rate.
    calc
      _ ≤ (D * Real.exp (((Real.pi + δ) * (N + 1 : ℝ)) * ∑ j, |w j|) / q) *
          (E * (1 + ‖w‖)^k * Real.exp (-Real.pi * ∑ j, |w j|) *
            (C * (1 + ‖w‖)^M * Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ j, |w j|) / 2))^2) :=
        mul_le_mul (div_le_div_of_nonneg_right (hρbound w) hq.le)
          (mul_le_mul_of_nonneg_right (hW w) (sq_nonneg _))
          (mul_nonneg hw₀ (sq_nonneg _)) (by positivity)
      _ = _ := by
        dsimp only [A]
        rw [add_comm k, pow_add, mul_comm 2 M, pow_mul, mul_pow, mul_pow, ← Real.exp_nat_mul]
        have hrate : δ * (N + 1 : ℝ) = Real.pi / 2 := by dsimp [δ]; field_simp
        generalize (∑ j, |w j|) = s
        have hexp :
            Real.exp (((Real.pi + δ) * (N + 1 : ℝ)) * s) *
                Real.exp (-Real.pi * s) *
                Real.exp ((2 : ℝ) * (-Real.pi * (N + 1 : ℝ) * s / 2)) =
              Real.exp (-(Real.pi / 2) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination s * hrate
        rw [← hexp]
        ring_nf

/-- At fixed cutoff the weighted square norm passes to the positive-regulator boundary,
using the bound of `j_test_boundary` and the integrability in `j_weighted_norm`
in Astra (24)–(25). -/
theorem tendsto_j_weighted_square_integral (N : ℕ) (R : TodaState N × ℝ → ℂ)
    (hR : productTest N R) (L : ℝ) (hL : 0 < L)
    (hi : ∀ α : ℝ, 0 < α → ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N))
    (J : TodaState (N + 1) → ℂ) (hJ : Continuous J) (C : ℝ) (M : ℕ)
    (hlim : TendstoLocallyUniformly
      (fun α : {r : ℝ // 0 < r} => jTransform N R α (hi α α.property)) J
        (comap Subtype.val (𝓝[>] (0 : ℝ))))
    (hbound : ∀ (α : ℝ) (hα : 0 < α), α ≤ 1 → ∀ w,
      ‖jTransform N R α (hi α hα) w‖ ≤ C * (1 + ‖w‖)^M *
        Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ j, |w j|) / 2)) :
    let F := fun (α : {r : ℝ // 0 < r}) w =>
      jWeight N L hL w * ‖jTransform N R α (hi α α.property) w‖^2
    let F₀ := fun w => jWeight N L hL w * ‖J w‖^2
    (∀ α, Integrable (F α) (sklyaninMeasure (N + 1))) ∧
    Integrable F₀ (sklyaninMeasure (N + 1)) ∧
    Tendsto (fun α => ∫ w, F α w ∂sklyaninMeasure (N + 1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ w, F₀ w ∂sklyaninMeasure (N + 1))) := by
  intro F F₀
  let l : Filter {r : ℝ // 0 < r} := comap Subtype.val (𝓝[>] (0 : ℝ))
  have : NeBot l := (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
    (mem_of_superset self_mem_nhdsWithin fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  let G (w : TodaState (N + 1)) := jWeight N L hL w *
    (C * (1 + ‖w‖)^M * Real.exp (-Real.pi * (N + 1 : ℝ) * (∑ j, |w j|) / 2))^2
  have hG : Integrable G (sklyaninMeasure (N + 1)) := integrable_j_weighted_test_majorant N L C hL M
  -- The weighted identity includes measurability and integrability at every positive regulator.
  have hF (α : {r : ℝ // 0 < r}) : Integrable (F α) (sklyaninMeasure (N + 1)) := by
    obtain ⟨_, h, _, _⟩ := j_weighted_norm N R hR L α hL α.property
    exact h
  have hsmall : ∀ᶠ α : {r : ℝ // 0 < r} in l, α.val ≤ 1 := by
    have h : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    exact h.comap Subtype.val
  have hW (w : TodaState (N + 1)) : 0 ≤ jWeight N L hL w :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hFG : ∀ᶠ α in l, ∀ w, F α w ≤ G w := hsmall.mono fun α hα w =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hbound α α.property hα w) 2) (hW w)
  -- Local uniform convergence gives each pointwise limit needed by dominated convergence.
  have hpt (w : TodaState (N + 1)) : Tendsto (fun α => F α w) l (𝓝 (F₀ w)) := by
    have hpoint := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ w)
    exact (hpoint.norm.pow 2).const_mul _
  have hWc : Continuous (jWeight N L hL) := by
    have hγ : Continuous (fun x : ℝ => Complex.Gamma ((L : ℂ) + Complex.I * x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      refine (Complex.differentiableAt_Gamma _ (fun n hn => ?_)).continuousAt.comp
        (by fun_prop)
      have h := congrArg Complex.re hn
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
        Complex.neg_re, Complex.natCast_re] at h
      linarith only [h, hL, Nat.cast_nonneg (α := ℝ) n]
    exact continuous_finsetProd _ fun j _ =>
      (((hγ.comp (continuous_apply j)).norm).div_const _).pow 2
  have hF₀ : Integrable F₀ (sklyaninMeasure (N + 1)) :=
    hG.mono' (hWc.mul (hJ.norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW w) (sq_nonneg _))]
        exact le_of_tendsto (hpt w) (hFG.mono fun _ h => h w))
  refine ⟨hF, hF₀, tendsto_integral_filter_of_dominated_convergence G
    (.of_forall fun α => (hF α).aestronglyMeasurable) ?_ hG (ae_of_all _ hpt)⟩
  exact hFG.mono fun α h => ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW w) (sq_nonneg _))]
    exact h w

/-- The fixed-(T) regulator boundary in `cauchy_full_boundary` allows a varying
amplitude on a common compact support, with the derivative bounds of
`boundary_fourier_uniform_tail`. This is the first limit in Astra (25). -/
theorem tendsto_cauchy_full_boundary_family {ι : Type*} (l : Filter ι) [l.IsCountablyGenerated]
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (B : ι → (Fin n → ℝ) → ℂ) (i₀ : ι)
    (hB : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i))
    (hK' : ∀ i, tsupport (B i) ⊆ K)
    (hderiv : ∀ k : ℕ, ∃ C : ℝ, ∀ i d, ‖iteratedFDeriv ℝ k (B i) d‖ ≤ C)
    (hlim : ∀ d, Tendsto (fun i => B i d) l (𝓝 (B i₀ d)))
    (ε : ι → ℝ) (hε : ∀ᶠ i in l, 0 < ε i) (hε₀ : Tendsto ε l (𝓝 0)) (T : ℝ) :
    ∃ hi : ∀ i v, Integrable (boundaryFourierIntegrand (B i) v),
      let S : Set (Fin n → ℝ) := {v | ∀ j, -T ≤ v j}
      let f := fun (i : ι) (d : Fin n → ℝ) =>
        B i d * Complex.exp (Complex.I * ↑(T * trace d)) *
          ∏ j, (((ε i : ℝ) : ℂ) + Complex.I * d j)⁻¹
      (∀ i, Integrable (boundaryFourier (B i) (hi i))) ∧
        (∀ i, 0 < ε i → Integrable (f i)) ∧
        Tendsto (fun i => ∫ d, f i d) l (𝓝 (∫ v in S, boundaryFourier (B i₀) (hi i₀) v)) := by
  obtain ⟨hi, htail⟩ := boundary_fourier_uniform_tail n K hK B hB hK' hderiv
  obtain ⟨C, hC, htail⟩ := htail (n + 1)
  obtain ⟨D, hD⟩ := hderiv 0
  let F i := boundaryFourier (B i) (hi i)
  let G (v : Fin n → ℝ) := C * (1 + ‖v‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hg : Integrable G := by
    refine Integrable.const_mul ?_ C
    apply integrable_one_add_norm
    rw [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have htail' (i : ι) (v : Fin n → ℝ) : ‖F i v‖ ≤ G v := by
    simpa only [F, G, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖v‖), Real.rpow_natCast,
      zpow_neg, zpow_natCast] using htail i v
  have hBi (i : ι) : Integrable (B i) :=
    (hB i).continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (hK' i))
  have hFc (i : ι) : StronglyMeasurable (F i) := by
    have h : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        boundaryFourierIntegrand (B i) p.1 p.2) := by
      have hB' := (hB i).continuous
      unfold boundaryFourierIntegrand
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'
  have hF (i : ι) : Integrable (F i) := hg.mono' (hFc i).aestronglyMeasurable (ae_of_all _ (htail' i))
  -- The Fourier transform converges at each frequency by compact-support domination.
  have hFlim (v : Fin n → ℝ) : Tendsto (fun i => F i v) l (𝓝 (F i₀ v)) := by
    have hdom : Integrable (K.indicator fun _ => D) :=
      (integrableOn_const hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun i =>
      (hi i v).aestronglyMeasurable) (.of_forall fun i => ae_of_all _ fun d => ?_) hdom
      (ae_of_all _ fun d => (hlim d).mul_const _)
    have hphase : ‖Complex.exp (-Complex.I * ↑(∑ j, v j * d j))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [boundaryFourierIntegrand, norm_mul, hphase, mul_one]
    by_cases hd : d ∈ K
    · simpa [hd] using hD i d
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hd (hK' i h)), norm_zero,
        indicator_of_notMem hd]
  let S : Set (Fin n → ℝ) := {v | ∀ j, -T ≤ v j}
  let H (i : ι) (v : Fin n → ℝ) :=
    Complex.exp (↑(-(ε i) * trace (v + fun _ => T)) : ℂ) * F i v
  have hreg (i : ι) (hp : 0 < ε i) :=
    regulated_orthant (B i) (hi i) (hB i).continuous (hBi i) T (ε i) hp
  refine ⟨hi, hF, fun i hp => (hreg i hp).1, ?_⟩
  -- On the shifted orthant the regulator contributes damping of modulus at most one.
  have hlim' : Tendsto (fun i => ∫ v in S, H i v) l (𝓝 (∫ v in S, F i₀ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (hε.mono fun i hp => (hreg i hp).2.1.aestronglyMeasurable) ?_ hg.integrableOn ?_
    · have hS : MeasurableSet S := (isClosed_Ici (a := fun _ : Fin n => -T)).measurableSet
      refine hε.mono fun i hp => (ae_restrict_mem hS).mono fun v hv => ?_
      have htrace : 0 ≤ trace (v + fun _ : Fin n => T) :=
        Finset.sum_nonneg fun j _ => neg_le_iff_add_nonneg.mp (hv j)
      have hdamp : Real.exp (-(ε i) * trace (v + fun _ : Fin n => T)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) htrace)
      dsimp only [H]
      rw [norm_mul, Complex.norm_exp_ofReal]
      exact (mul_le_of_le_one_left (norm_nonneg _) hdamp).trans (htail' i v)
    · refine ae_of_all _ fun v => ?_
      have hc : Continuous (fun z : ℝ =>
          Complex.exp (↑(-z * trace (v + fun _ : Fin n => T)) : ℂ)) := by fun_prop
      have he := (hc.continuousAt (x := 0)).tendsto.comp hε₀
      simpa only [Function.comp_apply, neg_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul, H] using he.mul (hFlim v)
  exact hlim'.congr' (hε.mono fun i hp => (hreg i hp).2.2.symm)

private theorem j_weight_le_one (N : ℕ) (L : ℝ) (hL : 0 < L) (w : TodaState (N + 1)) :
    jWeight N L hL w ≤ 1 := by
  unfold jWeight
  refine Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
  have hΓ : 0 < ‖Complex.Gamma (L : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa))
  have hj := div_le_one_of_le₀ (gamma_norm_real_shift L (w j) hL) hΓ.le
  simpa only [one_pow] using pow_le_pow_left₀
    (div_nonneg (norm_nonneg _) hΓ.le) hj 2

private theorem tendsto_j_weight (N : ℕ) (w : TodaState (N + 1)) :
    Tendsto (fun L : {r : ℝ // 0 < r} => jWeight N L L.property w)
      (comap Subtype.val atTop) (𝓝 1) := by
  let l : Filter {r : ℝ // 0 < r} := comap Subtype.val atTop
  have hval : Tendsto (Subtype.val : {r : ℝ // 0 < r} → ℝ) l atTop := tendsto_comap
  have hterm (j : Fin (N + 2)) : Tendsto (fun L : {r : ℝ // 0 < r} =>
        (‖Complex.Gamma ((L.val : ℂ) + Complex.I * w j)‖ / ‖Complex.Gamma (L.val : ℂ)‖)^2)
      l (𝓝 1) := by
    let z := Complex.I * (w j : ℂ)
    have hz : z.re = 0 := by simp [z, Complex.mul_re]
    have h := ((ratio_limit z).comp hval).norm.pow 2
    rw [norm_one, one_pow] at h
    refine h.congr' (Eventually.of_forall fun L => ?_)
    have hphase : ‖(L.val : ℂ)^z‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos L.property, hz, Real.rpow_zero]
    have he := congrArg norm (gamma_div_eq_ratio L.property z)
    rw [norm_div, norm_mul, hphase, mul_one] at he
    exact congrArg (· ^ 2) he.symm
  simpa only [jWeight, Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun j _ => hterm j)

/-- Fatou and dominated convergence remove the cutoff of Astra (25) once its weighted
square integrals converge to a finite limit, as in the last step of Astra (J). -/
theorem integrable_sq_of_j_weight_limit (N : ℕ) (J : TodaState (N + 1) → ℂ)
    (hJ : Continuous J) (m : ℝ) {ι : Type*} (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    (cutoff : ι → {r : ℝ // 0 < r}) (hcutoff : Tendsto cutoff l (comap Subtype.val atTop))
    (hI : ∀ (i : ι), Integrable (fun w => jWeight N (cutoff i) (cutoff i).property w * ‖J w‖^2)
      (sklyaninMeasure (N + 1)))
    (hlim : Tendsto (fun i : ι =>
      ∫ w, jWeight N (cutoff i) (cutoff i).property w * ‖J w‖^2 ∂sklyaninMeasure (N + 1))
      l (𝓝 m)) :
    Integrable (fun w => ‖J w‖^2) (sklyaninMeasure (N + 1)) ∧
      (∫ w, ‖J w‖^2 ∂sklyaninMeasure (N + 1)) = m := by
  let μ := sklyaninMeasure (N + 1)
  let F (i : ι) (w : TodaState (N + 1)) := jWeight N (cutoff i) (cutoff i).property w * ‖J w‖^2
  let G (w : TodaState (N + 1)) := ‖J w‖^2
  have hGm : Continuous G := hJ.norm.pow 2
  have hF₀ (i : ι) (w : TodaState (N + 1)) : 0 ≤ F i w :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hFG (w : TodaState (N + 1)) : Tendsto (fun i => F i w) l (𝓝 (G w)) := by
    simpa only [F, G, Function.comp_apply, one_mul] using ((tendsto_j_weight N w).comp hcutoff).mul_const (‖J w‖^2)
  have hIeq (i : ι) :
      (∫⁻ w, ENNReal.ofReal (F i w) ∂μ) = ENNReal.ofReal (∫ w, F i w ∂μ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hF₀ i)) (hI i).aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    apply ne_of_lt
    convert hasFiniteIntegral_iff_enorm.mp (hI i).2 using 1
    exact lintegral_congr fun w => (Real.enorm_eq_ofReal (hF₀ i w)).symm
  -- Fatou gives finite mass before removing the cutoff from the Bochner integral.
  have hfat : (∫⁻ w, ENNReal.ofReal (G w) ∂μ) ≤ ENNReal.ofReal m := by
    have hf := lintegral_liminf_le' (μ := μ) (u := l) (f := fun i w => ENNReal.ofReal (F i w))
      (fun i => (hI i).aemeasurable.ennreal_ofReal)
    have hpt (w : TodaState (N + 1)) :
        liminf (fun i => ENNReal.ofReal (F i w)) l = ENNReal.ofReal (G w) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hFG w)).liminf_eq
    simp_rw [hpt, hIeq] at hf
    have hm : Tendsto (fun i => ENNReal.ofReal (∫ w, F i w ∂μ)) l (𝓝 (ENNReal.ofReal m)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    rwa [hm.liminf_eq] at hf
  have hG : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_congr (fun w => Real.enorm_eq_ofReal (show 0 ≤ G w from sq_nonneg _))]
    exact hfat.trans_lt ENNReal.ofReal_lt_top
  -- The cutoff lies between zero and one, so the now-integrable square is a majorant.
  have hdc := tendsto_integral_filter_of_dominated_convergence (μ := μ) G
    (F := F) (.of_forall fun i => (hI i).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ i w)]
      exact mul_le_of_le_one_left (sq_nonneg _) (j_weight_le_one N (cutoff i) (cutoff i).property w))
    hG (ae_of_all _ hFG)
  exact ⟨hG, tendsto_nhds_unique hdc hlim⟩

/-- The mass and tails of `j_beta_concentration` make the log-odds beta density
an approximate identity for the bounded continuous pairing in Astra (J). -/
theorem tendsto_integral_jBeta (f : ℝ → ℂ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ u, ‖f u‖ ≤ B) :
    (∀ (L : {r : ℝ // 0 < r}), Integrable (fun u => (jBeta L L.property u : ℂ) * f u)) ∧
    Tendsto (fun L : {r : ℝ // 0 < r} => ∫ u, (jBeta L L.property u : ℂ) * f u)
      (comap Subtype.val atTop) (𝓝 (f 0)) := by
  let l : Filter {r : ℝ // 0 < r} := comap Subtype.val atTop
  have hB₀ : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  have hprod (L : {r : ℝ // 0 < r}) (g : ℝ → ℂ) (hg : Continuous g) (C : ℝ)
      (hC : ∀ u, ‖g u‖ ≤ C) : Integrable (fun u => (jBeta L L.property u : ℂ) * g u) := by
    have hm := (j_beta_concentration.1 L L.property).1.aestronglyMeasurable
    refine ((j_beta_concentration.1 L L.property).1.mul_const C).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul hg.aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jBeta_nonneg L L.property u)]
    exact mul_le_mul_of_nonneg_left (hC u) (jBeta_nonneg L L.property u)
  refine ⟨fun L => hprod L f hf B hB, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  -- Use continuity on a neighborhood of zero and the global bound on its complement.
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  let S : Set ℝ := {u | δ / 2 < |u|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have htail := (j_beta_concentration.2 (δ / 2) (half_pos hδ)).const_mul (2 * B)
  rw [mul_zero] at htail
  filter_upwards [(Metric.tendsto_nhds.mp htail (ε / 2) (half_pos hε))] with L hL
  let k := jBeta L L.property
  have hk₀ (u : ℝ) : 0 ≤ k u := jBeta_nonneg L L.property u
  obtain ⟨hk, hmass⟩ := j_beta_concentration.1 L L.property
  have hdiff (u : ℝ) : ‖f u - f 0‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith only [hB u, hB 0])
  have hi := hprod L (fun u => f u - f 0) (hf.sub continuous_const) (2 * B) hdiff
  have hi_const := hprod L (fun _ => f 0) continuous_const B (fun _ => hB 0)
  have hdiff_integral : (∫ u, (k u : ℂ) * (f u - f 0)) =
      (∫ u, (k u : ℂ) * f u) - f 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (hprod L f hf B hB) hi_const, integral_mul_const, integral_complex_ofReal,
      hmass, Complex.ofReal_one, one_mul]
  rw [dist_eq_norm, ← hdiff_integral]
  have hm := (hk.const_mul (ε / 2)).add ((hk.indicator hS).const_mul (2 * B))
  refine (norm_integral_le_of_norm_le hm (ae_of_all _ fun u => ?_)).trans_lt ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk₀ u)]
    change k u * ‖f u - f 0‖ ≤ ε / 2 * k u + 2 * B * S.indicator k u
    by_cases hu : u ∈ S
    · simp only [indicator_of_mem hu]
      exact (mul_le_mul_of_nonneg_left (hdiff u) (hk₀ u)).trans
        (by rw [mul_comm (2 * B)]; exact le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hk₀ u)))
    · have hu' : |u| ≤ δ / 2 := le_of_not_gt hu
      have hc : ‖f u - f 0‖ < ε / 2 := by
        rw [← dist_eq_norm]
        exact hclose (by simpa only [Real.dist_0_eq_abs] using hu'.trans_lt (half_lt_self hδ))
      simpa only [indicator_of_notMem hu, mul_zero, add_zero, mul_comm (ε / 2)] using
        mul_le_mul_of_nonneg_left hc.le (hk₀ u)
  · change (∫ u, ε / 2 * k u + 2 * B * S.indicator k u) < ε
    rw [integral_add (hk.const_mul _) ((hk.indicator hS).const_mul _), integral_const_mul,
      integral_const_mul, hmass, mul_one, integral_indicator hS]
    have he := (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hL :
      |(2 * B) * (∫ u in S, k u)| < ε / 2)).2
    linarith only [he]

private theorem contDiffAt_jGammaRatio (L : ℝ) (hL : 0 < L) (z : ℂ)
    (hz : -L < z.re) : ContDiffAt ℂ ∞ (gammaRatio L) z := by
  have hp : 0 < ((L : ℂ) + z).re := by simpa [add_comm] using neg_lt_iff_pos_add.mp hz
  have hg := (contDiffOn_gamma_positive _ hp).contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp)
  have hnum := hg.comp z (f := fun w : ℂ => (L : ℂ) + w) (by fun_prop)
  have hL₀ := Complex.ofReal_ne_zero.mpr hL.ne'
  have hpow : (fun w : ℂ => (L : ℂ)^w) = fun w => Complex.exp (Complex.log L * w) :=
    funext fun w => Complex.cpow_def_of_ne_zero hL₀ w
  have hden : ContDiff ℂ ∞ (fun w : ℂ => Complex.Gamma (L : ℂ) * (L : ℂ)^w) := by
    simp_rw [hpow]
    fun_prop
  exact hnum.div hden.contDiffAt
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa)) (Complex.cpow_ne_zero_iff.mpr (.inl hL₀)))

/-- Astra (9) gives compact derivative bounds for the normalized Gamma ratios
along positive integer cutoffs. Real Fréchet derivatives have the same bound
as the complex derivatives. The finite initial cutoffs use smoothness on the
closed right half-plane. -/
theorem j_gamma_ratio_real_derivatives {K : Set ℂ} (hK : IsCompact K)
    (hK₀ : ∀ z ∈ K, 0 ≤ z.re) (k : ℕ) :
    let F := fun (n : ℕ) (z : ℂ) =>
      Complex.Gamma (((n : ℝ) + 1 : ℝ) + z) /
        (Complex.Gamma (((n : ℝ) + 1 : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ)^z)
    (∀ n, ContDiffOn ℝ ∞ (F n) {z | -(1 : ℝ) < z.re}) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n z, z ∈ K → ‖iteratedFDeriv ℝ k (F n) z‖ ≤ C := by
  intro F
  have hC (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) : ContDiffAt ℂ ∞ (F n) z :=
    contDiffAt_jGammaRatio ((n : ℝ) + 1) (by positivity) z (lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hz)
  have he (n : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
      ‖iteratedFDeriv ℝ k (F n) z‖ = ‖iteratedDeriv k (F n) z‖ := by
    have he := ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
      ((hC n z hz).of_le (show (k : WithTop ℕ∞) ≤ ∞ by simp))
    rw [← he, Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine ⟨fun n z hz => ?_, ?_⟩
  · exact ((contDiffAt_jGammaRatio ((n : ℝ) + 1) (by positivity) z
      (lt_of_le_of_lt (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) hz)).restrict_scalars ℝ).contDiffWithinAt
  -- The compact convergence gives one bound for the entire tail of cutoffs.
  have ht := (tendstoLocallyUniformly_iff_forall_isCompact.mp (gamma_ratio_locally_uniform k)) K hK
  have hL : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have htail := hL.eventually (Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one)
  obtain ⟨m, hm⟩ := eventually_atTop.mp htail
  have hlim (z : ℂ) : ‖iteratedDeriv k (fun _ : ℂ => (1 : ℂ)) z‖ ≤ 1 := by
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_succ']
  have hfinite (n : Fin (m + 1)) :
      ∃ D : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ k (F n) z‖ ≤ D := by
    have hc : ContinuousOn (fun z => iteratedFDeriv ℝ k (F n) z) K := fun z hz =>
      (((hC n z (hK₀ z hz)).restrict_scalars ℝ).continuousAt_iteratedFDeriv
        (by simp : (k : WithTop ℕ∞) ≤ ∞)).continuousWithinAt
    obtain ⟨D, hD⟩ := hK.bddAbove_image hc.norm
    exact ⟨D, fun z hz => hD (mem_image_of_mem _ hz)⟩
  choose D hD using hfinite
  refine ⟨2 + ∑ n, max (D n) 0, by positivity, fun n z hz => ?_⟩
  by_cases hn : m ≤ n
  · have hd := hm n hn z hz
    change dist (iteratedDeriv k (fun _ : ℂ => (1 : ℂ)) z) (iteratedDeriv k (F n) z) < 1 at hd
    rw [he n z (hK₀ z hz)]
    exact ((norm_le_insert _ _).trans (add_le_add (hlim z) (by simpa only [dist_eq_norm, norm_sub_rev] using hd.le))).trans
      (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
        le_add_of_nonneg_right (a := (2 : ℝ)) (Finset.sum_nonneg fun i _ => le_max_right (D i) 0))
  · let i : Fin (m + 1) := ⟨n, Nat.lt_succ_of_lt (lt_of_not_ge hn)⟩
    refine (hD i z hz).trans ((le_max_left (D i) 0).trans ?_)
    exact (Finset.single_le_sum (fun i _ => le_max_right (D i) 0) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num))

/-- Restricting an iterated derivative to affine directions costs only the corresponding
power of the linear map norm. This controls both the difference-row slice in Astra
(17) and the affine arguments of the normalized Gamma ratios in (9). -/
theorem norm_iteratedFDeriv_j_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set F} (hU : IsOpen U) {f : F → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (a : F) (e : E →L[ℝ] F) (x : E) (hx : a + e x ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun d => f (a + e d)) x‖ ≤
      ‖iteratedFDeriv ℝ k f (a + e x)‖ * ‖e‖^k := by
  let V := (a + ·) ⁻¹' U
  let g := fun y => f (a + y)
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ g V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) fun _ hy => hy
  have he := e.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
    (hV.preimage e.continuous).uniqueDiffOn (show e x ∈ V from hx)
    (by simp : (k : WithTop ℕ∞) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen k (hV.preimage e.continuous) (show x ∈ e ⁻¹' V from hx),
    iteratedFDerivWithin_of_isOpen k hV (show e x ∈ V from hx), iteratedFDeriv_comp_add_left] at he
  change iteratedFDeriv ℝ k (fun d => f (a + e d)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ k f (a + e x))
      (fun _ : Fin k => e)

end

end PathLaws.Whittaker
