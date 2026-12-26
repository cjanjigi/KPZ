module

public import KPZErgodicity.Main.Busemann.BrownianRatioBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import KPZErgodicity.Main.Busemann.FiniteStartOrderAux
public import KPZErgodicity.Main.Busemann.BrownianStartProofs
public import GreensCDRP.SHE.SolutionFromDataAux

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- Standalone symmetrized determinant identity requested in the prover brief,
specialized from `symmetrized_product_integral`. The four hypotheses are the
one-point solution integrability certificates. -/
theorem finite_start_slope_determinant_integral
    (a w kx ky : ℝ → ℝ)
    (hax : Integrable (fun u => a u * kx u))
    (hay : Integrable (fun u => a u * ky u))
    (hbx : Integrable (fun u => a u * w u * kx u))
    (hby : Integrable (fun u => a u * w u * ky u)) :
    Integrable (fun p : ℝ × ℝ => a p.1 * a p.2 * (w p.2 - w p.1) *
      (kx p.1 * ky p.2 - ky p.1 * kx p.2)) (volume.prod volume) ∧
    (∫ p : ℝ × ℝ, a p.1 * a p.2 * (w p.2 - w p.1) *
      (kx p.1 * ky p.2 - ky p.1 * kx p.2) ∂(volume.prod volume)) =
      2 * ((∫ u, a u * kx u) * (∫ u, a u * w u * ky u) -
        (∫ u, a u * ky u) * (∫ u, a u * w u * kx u)) := by
  -- Specialize the accepted product identity and expand its integrand.
  have h := symmetrized_product_integral (fun u => a u * kx u)
    (fun u => a u * ky u) (fun u => a u * w u * kx u)
    (fun u => a u * w u * ky u) hax hay hbx hby
  have he : (fun p : ℝ × ℝ => a p.1 * a p.2 * (w p.2 - w p.1) *
      (kx p.1 * ky p.2 - ky p.1 * kx p.2)) =
      (fun p : ℝ × ℝ =>
        ((a p.1 * kx p.1) * (a p.2 * w p.2 * ky p.2) -
          (a p.1 * ky p.1) * (a p.2 * w p.2 * kx p.2)) -
        ((a p.1 * w p.1 * kx p.1) * (a p.2 * ky p.2) -
          (a p.1 * w p.1 * ky p.1) * (a p.2 * kx p.2))) := by
    funext p
    ring
  rw [he]
  exact h


-- A single Gaussian certificate supplies all absolute-tilt envelopes.
private theorem certificate_envelope (B : C(ℝ, ℝ)) (α : ℝ)
    (h : GreensCDRP.she_initial_data (brownianTiltFamily B α).1) (c : ℝ) :
    GreensCDRP.she_initial_data (fun z => Real.exp (B z + c * |z|)) := by
  refine ⟨(by fun_prop), (fun _ => Real.exp_pos _), ?_⟩
  intro q hq
  let d : ℝ := |c| + |α|
  have hi := h.2.2 (q / 2) (by positivity)
  have hb (z : ℝ) : c * |z| - α * z ≤ d * |z| := by
    have h₁ := (le_abs_self (c * |z|)).trans_eq (abs_mul c |z|)
    have h₂ := (neg_le_abs (α * z)).trans_eq (abs_mul α z)
    simp only [abs_abs] at h₁
    dsimp [d]
    linarith
  have hs (z : ℝ) : d * |z| ≤ (q / 2) * z ^ 2 + d ^ 2 / (2 * q) := by
    have hh := sq_nonneg (q * |z| - d)
    have hz : |z| ^ 2 = z ^ 2 := sq_abs z
    have hq' : 0 < 2 * q := by positivity
    have ht : (d * |z| - (q / 2) * z ^ 2) * (2 * q) ≤ d ^ 2 := by
      rw [← hz]
      nlinarith [hh]
    have := (le_div_iff₀ hq').2 ht
    linarith
  have hbound : Integrable (fun z => Real.exp (d ^ 2 / (2 * q)) *
      (Real.exp (-((q / 2) * z ^ 2)) * (brownianTiltFamily B α).1 z)) := hi.const_mul _
  apply hbound.mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  change Real.exp (-(q * z ^ 2)) * Real.exp (B z + c * |z|) ≤
    Real.exp (d ^ 2 / (2 * q)) *
      (Real.exp (-((q / 2) * z ^ 2)) * Real.exp (B z + α * z))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hb z, hs z]

/-- lm:mono: the solution certificate supplies Gaussian domination for all
intermediate tilts; differentiation and polymer stochastic order then compare
the spatial increments. -/
theorem brownian_finite_start_slope_order
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (S α β : ℝ) (hab : α ≤ β) :
    ∀ᵐ p ∂P.prod BM, ∀ U V : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 α S U →
      is_brownian_start_solution (Z p.1) p.2 β S V →
      ∀ (t x y : ℝ) (hst : S ≤ t), x ≤ y →
        finiteStartIncrements S S le_rfl U ((⟨t, hst⟩, x), (⟨t, hst⟩, y)) ≤
        finiteStartIncrements S S le_rfl V ((⟨t, hst⟩, x), (⟨t, hst⟩, y)) := by
  classical
  have hz := (GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ).and
    ((existsUnique_icm_dirac_polymer_ae_provider P W hW Z hZ).and
    ((icm_dirac_polymer_initial_marginal_ae_provider P W hW Z hZ).and
    ((icm_dirac_polymer_stoch_mono_ae_provider P W hW Z hZ).and
      (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ))))
  filter_upwards [Measure.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)) hz] with p hp
  intro U V hU hV t x y hst hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · change Real.log (brownianStartValue S U t hst x) -
      Real.log (brownianStartValue S U t hst x) ≤
      Real.log (brownianStartValue S V t hst x) - Real.log (brownianStartValue S V t hst x)
    simp only [sub_self, le_refl]
  by_cases heq : S = t
  · subst t
    rw [finiteStartIncrements_initial_eq (Z p.1) p.2 S α U hU,
      finiteStartIncrements_initial_eq (Z p.1) p.2 S β V hV]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hab (sub_pos.mpr hxy).le) _
  have hlt : S < t := lt_of_le_of_ne hst heq
  have hc := (brownianStartValue_solution (Z p.1) p.2 α S U hU t hlt x).1
  have henv (c : ℝ) := certificate_envelope p.2 α hc c
  have hdata (a : ℝ) : GreensCDRP.she_initial_data (brownianTiltFamily p.2 a).1 := by
    refine ⟨(brownianTiltFamily p.2 a).1.continuous.measurable.aemeasurable,
      (brownianTiltFamily p.2 a).2, ?_⟩
    intro q hq
    have hi := (henv |a|).2.2 q hq
    apply hi.mono' (by fun_prop)
    filter_upwards [] with z
    change |Real.exp (-(q * z ^ 2)) * Real.exp (p.2 z + a * z)| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have hh := (le_abs_self (a * z)).trans_eq (abs_mul a z)
    linarith
  have hmem (a : ℝ) : brownianInitialMeasure p.2 a ∈ GreensCDRP.icm :=
    GreensCDRP.she_initial_data_withDensity_mem_icm _ (hdata a)
  let g : ℝ → ℝ → ℝ := fun w z => GreensCDRP.greenFunction (Z p.1) 1 S z t w hlt
  have hgc (w : ℝ) : Continuous (g w) := by
    exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z p.1)).comp
      (show Continuous (fun z : ℝ =>
        (⟨(1, S, z, t, w), hlt⟩ : {q : ℝ × ℝ × ℝ × ℝ × ℝ //
          q.2.1 < q.2.2.2.1})) by fun_prop)
  have hgp (w z : ℝ) : 0 ≤ g w z := (mul_pos
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hlt) _)
    (hp.2.2.2.2 S z t w 1 hlt.le)).le
  have hint (w c : ℝ) : Integrable
      (fun z => g w z * Real.exp (p.2 z + c * |z|)) := by
    obtain ⟨R, hR, _⟩ := hp.1 _ (henv c) 1 zero_lt_one S
    exact (hR (⟨t, hlt⟩, w)).2.2.2.1
  have hmass (w a : ℝ) : 0 < ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) := by
    obtain ⟨R, hR, _⟩ := hp.1 _ (hdata a) 1 zero_lt_one S
    have hr := hR (⟨t, hlt⟩, w)
    have he : R (⟨t, hlt⟩, w) = ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
      hr.2.2.2.2.2.2
    rw [← he]
    exact hr.2.2.2.2.1
  -- Identify the derivative with the initial-coordinate expectation.
  have hmoment (a w : ℝ) (M : GreensCDRP.PathLaw S t)
      (hM : is_icm_dirac_polymer (Z p.1) S t hlt (brownianInitialMeasure p.2 a) w M) :
      Integrable (fun X => X ⟨S, le_rfl, hlt.le⟩) M.toMeasure ∧
      (∫ X, X ⟨S, le_rfl, hlt.le⟩ ∂M.toMeasure) =
        (∫ z : ℝ, g w z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g w z * Real.exp (p.2 z + a * z)) := by
    let f : ↥GreensCDRP.icm := ⟨brownianInitialMeasure p.2 a, (hmem a)⟩
    obtain ⟨hden, hm, hk, _, _⟩ := hp.2.2.1 S t hlt f w M hM
    obtain ⟨R, hR, _⟩ := hp.1 _ (hdata a) 1 zero_lt_one S
    have hr := hR (⟨t, hlt⟩, w)
    have hd : (GreensCDRP.superposition (Z p.1) 1 S t w hlt f.1).toReal =
        ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
      hr.2.2.2.2.2.1.symm.trans hr.2.2.2.2.2.2
    have hmap : M.toMeasure.map (fun X => X ⟨S, le_rfl, hlt.le⟩) =
        (brownianInitialMeasure p.2 a).withDensity (fun z => ENNReal.ofReal
          (g w z / (∫ z : ℝ, g w z * Real.exp (p.2 z + a * z)))) := by
      rw [hm, hk]
      simp only [piRfBoundaryDensity, hd]
      rfl
    exact finite_start_order_boundary_moment M.toMeasure _ (ContinuousMap.measurable_eval _)
      p.2 a (g w) (hgc w) (hgp w) _ (hmass w a) hmap
      (finite_start_order_partition_hasDerivAt (g w) p.2 (hgc w) (hgp w) (hint w) a).1
  -- Stochastic order gives the sign of the derivative after clipping.
  have hsign (a : ℝ) :
      (∫ z : ℝ, g x z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g x z * Real.exp (p.2 z + a * z)) ≤
      (∫ z : ℝ, g y z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g y z * Real.exp (p.2 z + a * z)) := by
    let f : ↥GreensCDRP.icm := ⟨brownianInitialMeasure p.2 a, (hmem a)⟩
    obtain ⟨M, hM, _⟩ := hp.2.1 S t hlt f x
    obtain ⟨N, hN, _⟩ := hp.2.1 S t hlt f y
    obtain ⟨hiM, heM⟩ := hmoment a x M hM
    obtain ⟨hiN, heN⟩ := hmoment a y N hN
    rw [← heM, ← heN]
    exact finite_start_order_boundary_expectation_le S t hlt M N
      (hp.2.2.2.1 S t hlt f x y hxy M N hM hN).2 hiM hiN
  -- A nonnegative derivative makes the difference of log partitions monotone.
  have hmono : Monotone (fun a : ℝ =>
      Real.log (∫ z : ℝ, g y z * Real.exp (p.2 z + a * z)) -
      Real.log (∫ z : ℝ, g x z * Real.exp (p.2 z + a * z))) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun a => (finite_start_order_log_partition_hasDerivAt (g y) p.2
        (hgc y) (hgp y) (hint y) a (hmass y a)).sub
        (finite_start_order_log_partition_hasDerivAt (g x) p.2
        (hgc x) (hgp x) (hint x) a (hmass x a)))
    exact fun a => sub_nonneg.mpr (hsign a)
  -- The physical solution relation recovers both prescribed endpoint tilts.
  have hread (a : ℝ) (U : BrownianStartSolution)
      (hU : is_brownian_start_solution (Z p.1) p.2 a S U) (w : ℝ) :
      brownianStartValue S U t hst w = ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
    (brownianStartValue_solution (Z p.1) p.2 a S U hU t hlt w).2.2.2.2.2.2
  change Real.log (brownianStartValue S U t hst y) -
    Real.log (brownianStartValue S U t hst x) ≤
    Real.log (brownianStartValue S V t hst y) - Real.log (brownianStartValue S V t hst x)
  rw [hread α U hU y, hread α U hU x, hread β V hV y, hread β V hV x]
  exact hmono hab

end KPZErgodicity
