module

public import PathLaws.Polymer.OCY.QWhittakerGiventalConvergence
public import PathLaws.Whittaker.Kernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # The q-Whittaker mass per lattice cell -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY PathLaws.Whittaker
open scoped BigOperators ENNReal Topology Classical

namespace KPZErgodicity.GridTail

noncomputable section

/-- The centered exponential of Borodin–Corwin `Qlemma`, Step 2. -/
def centeredPlancherel (N : ℕ) (τ ε : PositiveTime) (a : TodaState N) : ℂ :=
  let γ := τ.1 / ε.1 ^ 2
  let z := fun j => Complex.exp (Complex.I * ((ε.1 * a j : ℝ) : ℂ))
  Complex.exp ((γ : ℂ) * ∑ j, z j) /
    Complex.exp ((γ * (N + 1) : ℝ) + Complex.I * ((τ.1 / ε.1 * ∑ j, a j : ℝ) : ℂ))

/-- The torus normalization in Borodin–Corwin `meas`. -/
def torusConstant (N : ℕ) : ℝ :=
  ((2 * Real.pi) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹

/-- The normalized torus measure in Borodin–Corwin `Qlemma`, `meas`. -/
def centeredTorusWeight (N : ℕ) (ε : PositiveTime) (a : TodaState N) : ℂ :=
  let q := qWhittakerQ ε
  (torusConstant N : ℂ) *
    ∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
      qPochhammerInf q (Complex.exp (Complex.I * ((ε.1 * (a j - a k) : ℝ) : ℂ))) /
        ((ε.1 : ℂ) * qPochhammerInf q (q.1 : ℂ))

/-- The zero extension of the rescaled torus integrand in Borodin–Corwin
`Qlemma`, in the positive angle coordinates of `qPlancherelIntegrand`. -/
def centeredTorusIntegrand (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N)
    (a : TodaState N) : ℂ :=
  {b : TodaState N | ∀ j, |ε.1 * b j| ≤ Real.pi}.indicator
    (fun b => centeredPlancherel N τ ε b * star (centeredP N τ ε lam b) *
      centeredTorusWeight N ε b) a

private theorem norm_centeredTorusWeight (N : ℕ) (ε : PositiveTime) (a : TodaState N) :
    ‖centeredTorusWeight N ε a‖ ≤
      torusConstant N * Real.exp (((Real.pi + 1) * (N + 1 : ℝ)) * ∑ j, |a j|) := by
  have hC : 0 ≤ torusConstant N := by unfold torusConstant; positivity
  have hπ : 0 ≤ (Real.pi + 1) / 2 := by positivity
  have htri (j k : Fin (N + 1)) : |a j - a k| ≤ |a j| + |a k| := abs_sub _ _
  have hs : ∑ j, ∑ k ∈ Finset.univ.erase j, |a j - a k| ≤
      2 * (N + 1 : ℝ) * ∑ j, |a j| := by
    calc
      _ ≤ ∑ j, ∑ k : Fin (N + 1), (|a j| + |a k|) :=
        Finset.sum_le_sum fun j _ => (Finset.sum_le_sum fun k _ => htri j k).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
        ring
  simp only [centeredTorusWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC,
    norm_prod]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ ∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, Real.exp (((Real.pi + 1) / 2) * |a j - a k|) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (fun j _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => by
          simpa only [div_mul_eq_mul_div] using (norm_qPochhammerInf_torus_le ε (a j - a k)).2))
    _ ≤ _ := by
      simp_rw [← Real.exp_sum, ← Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hs hπ
      linarith only [this]

/-- Each rescaled torus integral in Borodin–Corwin `Qlemma` is absolutely
integrable on its compact spectral box. -/
theorem integrable_centeredTorusIntegrand (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition N) : Integrable (centeredTorusIntegrand N τ ε lam) := by
  have hset : {a : TodaState N | ∀ j, |ε.1 * a j| ≤ Real.pi} =
      Set.pi Set.univ (fun _ : Fin (N + 1) => Icc (-Real.pi / ε.1) (Real.pi / ε.1)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, abs_le, Set.mem_Icc,
      div_le_iff₀ ε.2, le_div_iff₀ ε.2, mul_comm ε.1]
  have hcompact : IsCompact {a : TodaState N | ∀ j, |ε.1 * a j| ≤ Real.pi} := by
    rw [hset]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hP : Continuous (centeredP N τ ε lam) := by
    unfold centeredP
    have hP : Continuous (qWhittakerP N (qWhittakerQ ε) lam) := by
      unfold qWhittakerP
      dsimp only
      fun_prop
    fun_prop
  have hW : Continuous (centeredTorusWeight N ε) := by
    unfold centeredTorusWeight
    have hq := continuous_qPochhammerInf (qWhittakerQ ε)
    fun_prop
  have hE : Continuous (centeredPlancherel N τ ε) := by
    unfold centeredPlancherel
    dsimp only
    exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  exact ((hE.mul hP.star).mul hW).continuousOn.integrableOn_compact hcompact
    |>.integrable_indicator hcompact.measurableSet

private theorem centeredTorus_dom (N : ℕ) (τ : PositiveTime) (R : ℝ) (hR : 0 ≤ R) :
    ∃ G : TodaState N → ℝ, Integrable G ∧
      ∀ (ε : PositiveTime), ε.1 ≤ 1 → ∀ lam : QPartition N,
        ‖qWhittakerRescale N τ ε lam‖ ≤ R →
        ∀ a, ‖centeredTorusIntegrand N τ ε lam a‖ ≤ G a := by
  obtain ⟨A, hA, d, hP⟩ := centeredP_polynomial N
  let B := A * ((1 + R)^d)^(N + 1)
  let D := (Real.pi + 1) * (N + 1 : ℝ)
  let G (a : TodaState N) :=
    B * torusConstant N * ∏ j, Real.exp (-(τ.1 / 6 * (a j)^2) + D * |a j|)
  have hG : Integrable G := (Integrable.fintype_prod (fun _ =>
    integrable_qPlancherel_gaussian_linear (τ.1 / 6) D (div_pos τ.2 (by norm_num)))).const_mul _
  refine ⟨G, hG, ?_⟩
  intro ε hε lam hx a
  have hC : 0 ≤ torusConstant N := by unfold torusConstant; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  by_cases ha : a ∈ {b : TodaState N | ∀ j, |ε.1 * b j| ≤ Real.pi}
  · have hP' : ‖centeredP N τ ε lam a‖ ≤ B := by
      refine (hP τ ε hε lam a).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
      have hp := Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => by positivity)
        (fun i _ => pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |qWhittakerRescale N τ ε lam i|)
          (add_le_add_right (by simpa only [Real.norm_eq_abs] using
            (norm_le_pi_norm (qWhittakerRescale N τ ε lam) i).trans hx) 1) d)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp
    simp only [centeredTorusIntegrand, Set.indicator_of_mem ha, norm_mul, norm_star]
    have hE := norm_qPlancherel_exponential_le N τ ε a ha
    have hW := norm_centeredTorusWeight N ε a
    refine (mul_le_mul (mul_le_mul hE hP' (norm_nonneg _) (Real.exp_pos _).le) hW
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hB)).trans_eq ?_
    dsimp only [G, D]
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Real.exp_add]
    ring_nf
  · rw [centeredTorusIntegrand, Set.indicator_of_notMem ha, norm_zero]
    dsimp only [G]
    positivity

private theorem tendsto_centeredTorusWeight (N : ℕ) (a : TodaState N) :
    Tendsto (fun ε => centeredTorusWeight N ε a)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (sklyaninDensity N (-a))) := by
  have h := tendsto_qTorus_sklyaninDensity N (-a)
  refine h.congr fun ε => ?_
  unfold centeredTorusWeight
  apply congrArg (fun t : ℂ => (torusConstant N : ℂ) * t)
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  congr 2
  simp only [Pi.neg_apply, neg_sub_neg, Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf

/-- The rescaled torus integral in Borodin–Corwin `Qlemma`, Steps 2–4,
converges to the spectral integral of the Whittaker entrance density. -/
theorem tendsto_centeredTorusIntegrand_integral (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition N) (x : TodaState N)
    (hx : Tendsto (fun ε => qWhittakerRescale N τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x)) :
    Integrable (whittakerEntranceIntegrand N τ x) ∧
    (∀ ε, Integrable (centeredTorusIntegrand N τ ε (lam ε))) ∧
    Tendsto (fun ε => ∫ a, centeredTorusIntegrand N τ ε (lam ε) a)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ a, whittakerEntranceIntegrand N τ x a)) := by
  refine ⟨integrable_whittakerEntranceIntegrand N τ x,
    fun ε => integrable_centeredTorusIntegrand N τ ε (lam ε), ?_⟩
  let L := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  have he : Tendsto (Subtype.val : PositiveTime → ℝ) L (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  let R := ‖x‖ + 1
  obtain ⟨G, hGi, hG⟩ := centeredTorus_dom N τ R (by positivity)
  -- The fixed Gaussian envelope dominates once the centered top row lies in its box.
  have hdom : ∀ᶠ ε in L, ∀ᵐ a ∂(volume : Measure (TodaState N)),
      ‖centeredTorusIntegrand N τ ε (lam ε) a‖ ≤ G a := by
    filter_upwards [he.eventually_lt_const zero_lt_one, hx.norm.eventually_lt_const (lt_add_one ‖x‖)]
      with ε he' hx'
    exact ae_of_all _ (hG ε he'.le (lam ε) hx'.le)
  have hpoint (a : TodaState N) :
      Tendsto (fun ε => centeredTorusIntegrand N τ ε (lam ε) a) L
        (𝓝 (whittakerEntranceIntegrand N τ x (-a))) := by
    have hin : ∀ᶠ ε in L, ∀ j, |ε.1 * a j| ≤ Real.pi := Filter.eventually_all.2 fun j => by
      have h : Tendsto (fun ε : PositiveTime => |ε.1 * a j|) L (𝓝 0) := by
        simpa only [zero_mul, abs_zero] using (he.mul_const (a j)).abs
      exact (h.eventually_lt_const Real.pi_pos).mono fun _ ha => ha.le
    have hP := (tendsto_centeredP N τ lam (fun _ => a) x a hx tendsto_const_nhds).star
    have hE := tendsto_qPlancherel_exponential N τ a
    have h := (hE.mul hP).mul (tendsto_centeredTorusWeight N a)
    rw [← givental_neg] at h
    have hlim : (↑(Real.exp (-(τ.1 * ∑ j, (a j)^2) / 2)) *
        giventalIntegral N x (-a)) * sklyaninDensity N (-a) = whittakerEntranceIntegrand N τ x (-a) := by
      simp only [whittakerEntranceIntegrand, giventalIntegral, Pi.neg_apply, neg_sq]
      ring_nf
    rw [hlim] at h
    refine h.congr' (hin.mono fun ε hε => ?_)
    exact (Set.indicator_of_mem (show a ∈ {b : TodaState N | ∀ j, |ε.1 * b j| ≤ Real.pi} from hε)
      (fun b => centeredPlancherel N τ ε b * star (centeredP N τ ε (lam ε) b) *
        centeredTorusWeight N ε b)).symm
  have h := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall fun ε => (integrable_centeredTorusIntegrand N τ ε (lam ε)).aestronglyMeasurable)
    hdom hGi (ae_of_all _ hpoint)
  -- Reflect the spectral variable to remove the conjugation from the torus polynomial.
  rw [integral_neg_eq_self] at h
  exact h

private def qFactor (ε : PositiveTime) : ℂ :=
  (ε.1 : ℂ) * qPochhammerInf (qWhittakerQ ε) (qWhittakerQ ε).1

private def polynomialNorm (N : ℕ) (ε : PositiveTime) : ℂ :=
  ∏ i : Fin N, qFactor ε ^ (i.val + 1)

private def phase (N : ℕ) (τ ε : PositiveTime) (a : TodaState N) : ℂ :=
  Complex.I * ((τ.1 / ε.1 * ∑ j, a j : ℝ) : ℂ)

private theorem qFactor_positive (ε : PositiveTime) :
    ∃ r : ℝ, 0 < r ∧ qFactor ε = (r : ℂ) := by
  let q := qWhittakerQ ε
  obtain ⟨hreal, hpos, _⟩ := PathLaws.Macdonald.qPochhammerInf_ofReal_bounds q
    (a := q.1) ⟨q.2.1.le, q.2.2⟩
  refine ⟨_, mul_pos ε.2 ((Real.exp_pos _).trans_le hpos), ?_⟩
  unfold qFactor
  simpa only [q, Complex.ofReal_mul] using congrArg (fun z : ℂ => (ε.1 : ℂ) * z) hreal

private theorem polynomialNorm_ne_zero (N : ℕ) (ε : PositiveTime) :
    polynomialNorm N ε ≠ 0 := by
  obtain ⟨r, hr, hq⟩ := qFactor_positive ε
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hq]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')

private theorem polynomialNorm_pair (N : ℕ) (ε : PositiveTime) :
    polynomialNorm N ε * star (polynomialNorm N ε) = qFactor ε ^ ((N + 1) * N) := by
  have hsum : (∑ i : Fin N, (i.val + 1)) * 2 = (N + 1) * N := by
    have heq : (∑ i : Fin N, (i.val + 1)) = ∑ i : Fin (N + 1), i.val := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero_add]
    rw [heq, Fin.sum_univ_eq_sum_range (fun i : ℕ => i) (N + 1)]
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (N + 1)
  obtain ⟨r, _, hr⟩ := qFactor_positive ε
  have hreal : star (qFactor ε) = qFactor ε := by rw [hr]; simp
  rw [polynomialNorm, Finset.prod_pow_eq_pow_sum, star_pow, hreal, ← pow_add, ← mul_two, hsum]

private theorem centeredP_factor (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition N) (a : TodaState N) :
    centeredP N τ ε lam a =
      polynomialNorm N ε * Complex.exp (-phase N τ ε a) *
        qWhittakerP N (qWhittakerQ ε) lam (fun j => Complex.exp (Complex.I * ((ε.1 * a j : ℝ) : ℂ))) := by
  simp only [centeredP, polynomialNorm, qFactor, phase, Complex.ofReal_mul, mul_assoc]

private theorem centeredP_zero_spectrum (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    centeredP N τ ε lam 0 = polynomialNorm N ε * qWhittakerP N (qWhittakerQ ε) lam (fun _ => 1) := by
  rw [centeredP_factor]
  simp [phase]

private theorem centeredPlancherel_factor (N : ℕ) (τ ε : PositiveTime) (a : TodaState N) :
    centeredPlancherel N τ ε a =
      Complex.exp (((τ.1 / ε.1^2 : ℝ) : ℂ) *
        ∑ j, Complex.exp (Complex.I * ((ε.1 * a j : ℝ) : ℂ))) *
      (Real.exp (-(τ.1 / ε.1^2 * (N + 1)) : ℝ) : ℂ) * Complex.exp (-phase N τ ε a) := by
  unfold centeredPlancherel phase
  dsimp only
  rw [div_eq_mul_inv, ← Complex.exp_neg, neg_add, Complex.exp_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, mul_assoc]

private theorem centeredTorusWeight_factor (N : ℕ) (ε : PositiveTime) (a : TodaState N) :
    centeredTorusWeight N ε a =
      ((∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
          qPochhammerInf (qWhittakerQ ε)
            (Complex.exp (Complex.I * ((ε.1 * a j : ℝ) : ℂ)) /
              Complex.exp (Complex.I * ((ε.1 * a k : ℝ) : ℂ)))) /
        ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))) /
      (polynomialNorm N ε * star (polynomialNorm N ε)) := by
  have hdiff (j k : Fin (N + 1)) :
      Complex.exp (Complex.I * ((ε.1 * (a j - a k) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ε.1 * a j : ℝ) : ℂ)) /
        Complex.exp (Complex.I * ((ε.1 * a k : ℝ) : ℂ)) := by
    rw [← Complex.exp_sub]
    apply congrArg Complex.exp
    push_cast
    ring
  have hf : qFactor ε = (ε.1 : ℂ) * qPochhammerInf (qWhittakerQ ε) (qWhittakerQ ε).1 := rfl
  simp only [centeredTorusWeight, hdiff, ← hf, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, polynomialNorm_pair]
  unfold torusConstant
  push_cast
  rw [← pow_mul, Nat.mul_comm N (N + 1)]
  ring

private theorem torus_mem_smul (N : ℕ) (ε : PositiveTime) (a : TodaState N) :
    ε.1 • a ∈ qPlancherelTorus N ↔ ∀ j, |ε.1 * a j| ≤ Real.pi := by
  simp only [qPlancherelTorus, Set.mem_pi, Set.mem_univ, true_implies, Pi.smul_apply,
    smul_eq_mul, Set.mem_Icc, abs_le]

/-- In Borodin–Corwin `Skewlemma` and `Qlemma`, the printed reciprocal
prefactor has exponent (n−1)(n−2)/2, while the row product in rank n has
exponent n(n−1)/2. This calculation uses the corrected exponent by cancelling
the exact products in the two Givental normalizations and the normalized torus
weight. The phase cancels against the centered exponential. -/
private theorem centeredTorusIntegrand_eq (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition N) (a : TodaState N) :
    centeredP N τ ε lam 0 * centeredTorusIntegrand N τ ε lam a =
      (qWhittakerP N (qWhittakerQ ε) lam (fun _ => 1) *
        (Real.exp (-(τ.1 / ε.1^2 * (N + 1)) : ℝ) : ℂ)) *
      (qPlancherelTorus N).indicator (qPlancherelIntegrand N (qWhittakerQ ε)
        (qWhittakerGamma τ ε) lam) (ε.1 • a) := by
  by_cases ha : a ∈ {b : TodaState N | ∀ j, |ε.1 * b j| ≤ Real.pi}
  · rw [centeredTorusIntegrand, Set.indicator_of_mem ha,
      Set.indicator_of_mem ((torus_mem_smul N ε a).2 ha)]
    rw [centeredP_zero_spectrum, centeredP_factor, centeredPlancherel_factor,
      centeredTorusWeight_factor]
    have hphase : star (Complex.exp (-phase N τ ε a)) = Complex.exp (phase N τ ε a) := by
      change (starRingEnd ℂ) (Complex.exp (-phase N τ ε a)) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [phase]
    simp only [star_mul, hphase, qPlancherelIntegrand, qWhittakerGamma, Pi.smul_apply, smul_eq_mul]
    have hn := polynomialNorm_ne_zero N ε
    have hsn : star (polynomialNorm N ε) ≠ 0 := star_ne_zero.mpr hn
    -- Combine the opposite phases before cancelling the product normalization.
    rw [show Complex.exp (phase N τ ε a) = (Complex.exp (-phase N τ ε a))⁻¹ by
      rw [← Complex.exp_neg, neg_neg]]
    field_simp [hn, hsn, Complex.exp_ne_zero]
  · have hneg : ε.1 • a ∉ qPlancherelTorus N := fun h => ha ((torus_mem_smul N ε a).1 h)
    simp only [centeredTorusIntegrand, Set.indicator_of_notMem ha, Set.indicator_of_notMem hneg, mul_zero]

/-- The change of variables in Borodin–Corwin `Qlemma` produces the
top-row cell volume `ε^(N+1)` in the mass. -/
private theorem centeredTorusIntegral_eq (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    Integrable (centeredTorusIntegrand N τ ε lam) ∧
    centeredP N τ ε lam 0 * (∫ a, centeredTorusIntegrand N τ ε lam a) =
      (qWhittakerP N (qWhittakerQ ε) lam (fun _ => 1) *
        (Real.exp (-(τ.1 / ε.1^2 * (N + 1)) : ℝ) : ℂ)) *
      (((ε.1 : ℂ)^(N + 1))⁻¹ *
        ∫ θ in qPlancherelTorus N,
          qPlancherelIntegrand N (qWhittakerQ ε) (qWhittakerGamma τ ε) lam θ) := by
  refine ⟨integrable_centeredTorusIntegrand N τ ε lam, ?_⟩
  rw [← integral_const_mul]
  simp_rw [centeredTorusIntegrand_eq]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := ε.2.le)]
  have hm : MeasurableSet (qPlancherelTorus N) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [Module.finrank_fin_fun, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    integral_indicator hm]

private def inverseNorm (N : ℕ) (ε : PositiveTime) (lam : QPartition N) : ℂ :=
  let q := qWhittakerQ ε
  ∏ j : Fin N, qPochhammerInf q ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1))

/-- The scaled mass of Borodin–Corwin `Qlemma` is the zero-spectrum
polynomial times the centered torus integral and inverse squared norm. -/
private theorem scaled_mass_eq (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    qWhittakerMass N (qWhittakerQ ε) (qWhittakerGamma τ ε) lam / ε.1^(N + 1) =
      ((centeredP N τ ε lam 0 * ∫ a, centeredTorusIntegrand N τ ε lam a) *
        inverseNorm N ε lam).re := by
  rw [(centeredTorusIntegral_eq N τ ε lam).2]
  unfold qWhittakerMass inverseNorm
  rw [← Complex.div_ofReal_re, Complex.ofReal_pow]
  congr 1
  simp only [qWhittakerGamma]
  ring_nf

private theorem inverseNorm_eq_real (N : ℕ) (ε : PositiveTime) (lam : QPartition N) :
    (↑(inverseNorm N ε lam).re : ℂ) = inverseNorm N ε lam := by
  let q := qWhittakerQ ε
  let d (j : Fin N) := lam.1 j.castSucc - lam.1 j.succ + 1
  have h (j : Fin N) :
      qPochhammerInf q ((q.1 : ℂ) ^ d j) =
        (↑(qPochhammerInf q ((q.1 : ℂ) ^ d j)).re : ℂ) := by
    have hj : q.1 ^ d j ∈ Ico (0 : ℝ) 1 :=
      ⟨pow_nonneg q.2.1.le _, pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero _)⟩
    simpa only [Complex.ofReal_pow] using (PathLaws.Macdonald.qPochhammerInf_ofReal_bounds q hj).1
  have heq : inverseNorm N ε lam =
      (↑(∏ j : Fin N, (qPochhammerInf q ((q.1 : ℂ) ^ d j)).re) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => h j
  rw [heq, Complex.ofReal_re]

private theorem tendsto_inverseNorm (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition N) (x : TodaState N)
    (hx : Tendsto (fun ε => qWhittakerRescale N τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x)) :
    Tendsto (fun ε => inverseNorm N ε (lam ε)) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  let L := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  have ht : Tendsto (Subtype.val : PositiveTime → ℝ) L (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin N))
    (fun j _ => ((tendsto_pi_nhds.1 hx j.succ).sub (tendsto_pi_nhds.1 hx j.castSucc)).rexp)
  have hu := ht.mul hs
  rw [zero_mul] at hu
  have hb ε := qWhittaker_inverse_norm_scaled_bounds N τ ε (lam ε)
  have he : Tendsto (fun ε => 1 - (inverseNorm N ε (lam ε)).re) L (𝓝 0) :=
    squeeze_zero (fun ε => sub_nonneg.mpr (hb ε).1.2) (fun ε => (hb ε).2) hu
  have hreal : Tendsto (fun ε => (inverseNorm N ε (lam ε)).re) L (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he
    simpa only [sub_sub_cancel, sub_zero] using h
  simpa only [Function.comp_def, Complex.ofReal_one, inverseNorm_eq_real] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)

private theorem givental_zero_spectrum_eq (N : ℕ) (x : TodaState N) :
    giventalIntegral N x 0 = (Classical.choose (existsUnique_whittaker_value N x).exists : ℝ) := by
  have h := (Classical.choose_spec (existsUnique_whittaker_value N x).exists).2.2
  unfold giventalIntegral
  rw [h, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [whittakerFourierIntegrand, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Borodin–Corwin `Qlemma` and the top-row marginal of `theorem26`.
At every converging centered lattice row, the mass per cell volume converges
to the guarded zero-drift Whittaker entrance density. -/
theorem tendsto_scaled_qWhittakerMass (N : ℕ) (τ : PositiveTime)
    (lam : PositiveTime → QPartition N) (x : TodaState N)
    (hx : Tendsto (fun ε => qWhittakerRescale N τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x)) :
    Tendsto (fun ε =>
      qWhittakerMass N (qWhittakerQ ε) (qWhittakerGamma τ ε) (lam ε) / ε.1^(N + 1))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (whittakerEntranceDensity N τ (integrable_whittakerEntranceIntegrand N τ) x)) := by
  have hP := tendsto_centeredP N τ lam (fun _ => 0) x 0 hx tendsto_const_nhds
  have hI := (tendsto_centeredTorusIntegrand_integral N τ lam x hx).2.2
  have hD := tendsto_inverseNorm N τ lam x hx
  have h := Complex.continuous_re.continuousAt.tendsto.comp ((hP.mul hI).mul hD)
  simp only [givental_zero_spectrum_eq, mul_one, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  exact h.congr fun ε => (scaled_mass_eq N τ ε (lam ε)).symm

end

end KPZErgodicity.GridTail
