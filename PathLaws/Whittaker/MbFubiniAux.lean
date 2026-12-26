module

public import PathLaws.Whittaker.KernelGrowth
public import PathLaws.Whittaker.GustafsonShiftAux

@[expose] public section

open MeasureTheory Filter Set Complex
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped Topology

namespace PathLaws.Whittaker.MbFubiniAux
noncomputable section

-- Reflect the middle row in two successive Λ factors. The adjacent logarithms
-- telescope, so the two trace increments are exchanged as well as the energies.
private lemma reflect_row {n : ℕ} (x : Fin (n + 2) → ℝ) (z : Fin n → ℝ) :
    ∃ c : Fin (n + 1) → ℝ, trace c = trace x + trace z ∧ ∀ u : Fin (n + 1) → ℝ,
      let E := fun v : Fin (n + 1) → ℝ =>
        (∑ i, (Real.exp (v i - x i.castSucc) + Real.exp (x i.succ - v i))) +
        ∑ i, (Real.exp (z i - v i.castSucc) + Real.exp (v i.succ - z i))
      E (c - u) = E u := by
  let A : Fin (n + 1) → ℝ := Fin.cons (Real.exp (-x 0))
    (fun i => Real.exp (-x i.succ.castSucc) + Real.exp (-z i))
  let B : Fin (n + 1) → ℝ := Fin.snoc
    (fun i => Real.exp (x i.castSucc.succ) + Real.exp (z i)) (Real.exp (x (Fin.last _)))
  have ha (i) : 0 < A i := by
    induction i using Fin.cases <;> simp [A] <;> positivity
  have hb (i) : 0 < B i := by
    induction i using Fin.lastCases <;> simp [B] <;> positivity
  let c := fun i => Real.log (B i) - Real.log (A i)
  refine ⟨c, ?_, ?_⟩
  · have h (i : Fin n) : Real.log (B i.castSucc) - Real.log (A i.succ) =
        x i.succ.castSucc + z i := by
      apply Real.exp_injective
      rw [Real.exp_sub, Real.exp_log (hb _), Real.exp_log (ha _), div_eq_iff (ha _).ne']
      simp only [A, B, Fin.snoc_castSucc, Fin.cons_succ, Fin.succ_castSucc, mul_add,
        ← Real.exp_add, add_neg_cancel_right]
      ring_nf
    simp only [trace, c, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc (fun i => Real.log (B i)), Fin.sum_univ_succ (fun i => Real.log (A i)),
      add_comm (Real.log (A 0)), add_sub_add_comm, ← Finset.sum_sub_distrib]
    simp only [h, Finset.sum_add_distrib, A, B, Fin.cons_zero, Fin.snoc_last, Real.log_exp]
    rw [Fin.sum_univ_castSucc x, Fin.sum_univ_succ (fun i => x i.castSucc)]
    simp only [Fin.castSucc_zero]
    ring
  · have splitE (v : Fin (n + 1) → ℝ) :
        (∑ i, (Real.exp (v i - x i.castSucc) + Real.exp (x i.succ - v i))) +
        (∑ i, (Real.exp (z i - v i.castSucc) + Real.exp (v i.succ - z i))) =
        (∑ i, A i * Real.exp (v i)) + ∑ i, B i * Real.exp (-v i) := by
      simp only [Finset.sum_add_distrib]
      rw [Fin.sum_univ_succ (fun i => A i * _), Fin.sum_univ_castSucc (fun i => B i * _),
        Fin.sum_univ_succ (fun i => Real.exp (v i - _)),
        Fin.sum_univ_castSucc (fun i => Real.exp (x i.succ - v i))]
      simp only [A, B, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.castSucc_zero, Fin.succ_last, add_mul, ← Real.exp_add, Finset.sum_add_distrib,
        sub_eq_add_neg, add_comm (v _) (-_)]
      ring
    intro u E
    dsimp [E]
    rw [splitE, splitE, add_comm _ (∑ i, B i * Real.exp (-u i))]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      simp only [c, neg_sub, Real.exp_sub, Real.exp_log (ha i),
        Real.exp_log (hb i), Real.exp_neg] <;>
      field_simp [(ha i).ne', (hb i).ne']

private lemma double_row (N : ℕ) (x : TodaState (N + 2)) (a : TodaState N) (r s : ℝ) :
    let F := fun (u : TodaState (N + 1)) (z : TodaState N) =>
      lambdaKernel (N + 1) s x u * (lambdaKernel N r u z * giventalIntegral N z a)
    Integrable (Function.uncurry F) (volume.prod volume) ∧
    giventalIntegral (N + 2) x (Fin.snoc (Fin.snoc a r) s) =
      ∫ p, Function.uncurry F p ∂volume.prod volume := by
  intro F
  have hc : Continuous (Function.uncurry F) := by
    have hg : Continuous (fun p : TodaState (N + 1) × TodaState N => giventalIntegral N p.2 a) :=
      (givental_kernel_domain N).1.comp (continuous_snd.prodMk continuous_const)
    unfold Function.uncurry F lambdaKernel trace
    fun_prop
  have hi (u) : Integrable (F u) := (givental_succ_lambda N u a r).1.const_mul _
  -- The zero-spectrum row recursion integrates the absolute majorant exactly.
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
    refine (givental_succ_lambda (N + 1) x (Fin.snoc (0 : TodaState N) (0 : ℝ)) s).1.norm.mono'
      hc.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun u => ?_)
    have h := givental_succ_lambda N u 0 0
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), norm_mul]
    simp only [Function.uncurry, F, norm_mul, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [h.2]
    refine le_trans ?_ (integral_re h.1).le
    apply integral_mono (by simpa only [norm_mul] using (givental_succ_lambda N u a r).1.norm) h.1.re
    intro z
    simp only [lambdaKernel, norm_exp, ofReal_zero, mul_zero, zero_mul, zero_sub,
      ← ofReal_neg, ← ofReal_exp, mul_re, ofReal_im, ofReal_re, sub_zero, I_re, I_im,
      show (RCLike.re : ℂ → ℝ) = Complex.re from rfl, sub_re]
    exact mul_le_mul_of_nonneg_left ((givental_kernel_domain _).2 z a) (Real.exp_nonneg _)
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI, (givental_succ_lambda _ _ _ _).2]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only [Function.uncurry, F]
    rw [(givental_succ_lambda N u a r).2, ← integral_const_mul])

-- At fixed lower row use the reflection in the middle integral. In rank two
-- the lower row is empty, so the remaining factor is the rank-one phase.
private lemma swap_last (N : ℕ) (a : TodaState N) (s : ℝ) (x : TodaState (N + 1)) :
    let r := a (Fin.last N)
    giventalIntegral (N + 1) x (Fin.snoc a s) =
    giventalIntegral (N + 1) x (Fin.snoc (Fin.snoc (Fin.init a) s) r) := by
  intro r
  cases N with
  | zero =>
    obtain ⟨c, hc, he⟩ := reflect_row x (fun i : Fin 0 => i.elim0)
    simp only [Finset.sum_of_isEmpty, add_zero] at he
    simp only [trace, Finset.sum_of_isEmpty, add_zero] at hc
    rw [(givental_succ_lambda _ _ _ _).2, (givental_succ_lambda _ _ _ _).2,
      ← integral_sub_left_eq_self _ volume c]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [givental_rank_one, givental_rank_one,
      show Fin.snoc (Fin.init a) s (0 : Fin 1) = s from Fin.snoc_last _ _]
    simp only [lambdaKernel, ← Complex.exp_add, trace, r, Fin.last_zero]
    rw [he u, Fin.sum_univ_one (c - u), Fin.sum_univ_one u, Pi.sub_apply]
    rw [Fin.sum_univ_one] at hc
    rw [hc]
    push_cast
    ring_nf
  | succ n =>
    let b := Fin.init a
    have ha : Fin.snoc b r = a := Fin.snoc_init_self a
    rw [← show giventalIntegral (n + 2) x (Fin.snoc (Fin.snoc b r) s) =
        giventalIntegral (n + 2) x (Fin.snoc a s) by rw [ha],
      (double_row n x b r s).2, (double_row n x b s r).2,
      integral_prod_symm _ (double_row n x b r s).1, integral_prod_symm _ (double_row n x b s r).1]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    obtain ⟨c, hc, he⟩ := reflect_row x z
    dsimp only
    rw [← integral_sub_left_eq_self _ volume c]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    have ht : trace (c - u) = trace x + trace z - trace u := by
      simp only [trace, Pi.sub_apply, Finset.sum_sub_distrib] at *
      rw [hc]
    dsimp only [Function.uncurry]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    simp only [lambdaKernel, ht, ← Complex.exp_add, sub_add_sub_comm, ← ofReal_add, he u]
    push_cast
    ring_nf

private lemma snoc_dist {n : ℕ} (a : Fin n → ℝ) (y : ℝ) :
    spectralDistance (Fin.snoc a y : Fin (n + 1) → ℝ) =
      spectralDistance a + ∑ i, |a i - y| := by
  simp only [spectralDistance, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [show ∀ i : Fin (n + 1), ¬Fin.last n < i from fun i => not_lt.mpr (Fin.le_last i),
    ite_false, Finset.sum_const_zero, add_zero]
  simp_rw [Fin.sum_univ_castSucc (n := n)]
  simp [Finset.sum_add_distrib]

private lemma sum_snoc {n : ℕ} (a : Fin n → ℝ) (y t : ℝ) :
    (∑ i, |(Fin.snoc a y : Fin (n + 1) → ℝ) i - t|) = (∑ i, |a i - t|) + |y - t| := by
  rw [Fin.sum_univ_castSucc]
  simp

-- Move a largest parameter to the final slot, tracking the distance through each swap.
private lemma peel (N : ℕ) (a : TodaState N) :
    ∃ b : Fin N → ℝ, ∃ r : ℝ, (∀ i, b i ≤ r) ∧
      (∀ x, giventalIntegral N x a = giventalIntegral N x (Fin.snoc b r)) ∧
      spectralDistance a = spectralDistance (Fin.snoc b r : TodaState N) ∧
      ∀ t, (∑ i, |a i - t|) = ∑ i, |(Fin.snoc b r : TodaState N) i - t| := by
  induction N with
  | zero => exact ⟨Fin.init a, a (Fin.last 0), fun i => i.elim0, by rw [Fin.snoc_init_self]; simp⟩
  | succ n ih =>
    obtain ⟨b, r, hb, he, hd, hf⟩ := ih (Fin.init a)
    let s := a (Fin.last (n + 1))
    let u : TodaState n := Fin.snoc b r
    have ha : Fin.snoc (Fin.init a) s = a := Fin.snoc_init_self _
    have hg (x) : giventalIntegral (n + 1) x a = giventalIntegral (n + 1) x (Fin.snoc u s) := by
      conv => lhs; rw [← ha]
      rw [(givental_succ_lambda _ _ _ _).2, (givental_succ_lambda _ _ _ _).2]
      simp_rw [he]
      rfl
    have hD : spectralDistance a = spectralDistance u + ∑ i, |u i - s| := by
      conv => lhs; rw [← ha]
      rw [snoc_dist, hd, hf]
    have hF (t : ℝ) : (∑ i, |a i - t|) = (∑ i, |u i - t|) + |s - t| := by
      conv => lhs; rw [← ha]
      rw [sum_snoc, hf]
    rcases le_total r s with h|h
    · refine ⟨u, s, ?_, hg, by rw [snoc_dist, hD], fun t => by rw [sum_snoc, hF]⟩
      intro i
      induction i using Fin.lastCases with
      | last => simpa [u] using h
      | cast i => simpa [u] using (hb i).trans h
    · refine ⟨Fin.snoc b s, r, ?_, ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using h
        | cast i => simpa using hb i
      · intro x
        rw [hg, swap_last]
        simp [u]
      · rw [hD, snoc_dist, snoc_dist, show u = Fin.snoc b r from rfl, snoc_dist,
          sum_snoc, sum_snoc, abs_sub_comm r s]
        ring
      · intro t
        rw [hF, sum_snoc, sum_snoc, sum_snoc]
        ring

-- A real translation changes every Givental increment by the same amount.
private lemma translate (N : ℕ) (a x : TodaState N) (t : ℝ) :
    giventalIntegral N (x + fun _ => t) a =
      cexp (I * ↑(trace a * t)) * giventalIntegral N x a := by
  induction N with
  | zero =>
    rw [givental_rank_one, givental_rank_one, ← Complex.exp_add]
    rw [trace, Fin.sum_univ_one, Pi.add_apply]
    push_cast
    ring_nf
  | succ n ih =>
    let b := Fin.init a
    let s := a (Fin.last (n + 1))
    have ha : Fin.snoc b s = a := Fin.snoc_init_self _
    have ht : trace a = trace b + s := Fin.sum_univ_castSucc _
    rw [ht, ← ha, (givental_succ_lambda _ _ _ _).2, (givental_succ_lambda _ _ _ _).2,
      ← integral_const_mul, ← integral_add_right_eq_self _ (fun _ => t)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [ih, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [lambdaKernel, Pi.add_apply, add_sub_add_right_eq_sub, ← Complex.exp_add,
      trace, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring_nf

-- Separate the two directed edge sums. A common translation multiplies them
-- by opposite exponentials, which also define the continuation in w.
private def up {n : ℕ} (x : TodaState (n + 1)) (z : TodaState n) :=
  ∑ i, Real.exp (z i - x i.castSucc)

private def down {n : ℕ} (x : TodaState (n + 1)) (z : TodaState n) :=
  ∑ i, Real.exp (x i.succ - z i)

private def row {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s : ℝ) (w : ℂ)
    (z : TodaState n) : ℂ :=
  cexp (I * ↑(s * (trace x - trace z)) - (cexp w * ↑(up x z) + cexp (-w) * ↑(down x z))) *
    giventalIntegral n z b

-- Translate the entire lower triangle and collect its phase with the top row phase.
private lemma real_row {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s t : ℝ) :
    Integrable (row x b s t) ∧ (∫ z, row x b s t z) =
      cexp (I * ↑(((n + 1 : ℝ) * s - trace b) * t)) *
        giventalIntegral (n + 1) x (Fin.snoc b s) := by
  let F := fun z => lambdaKernel n s x z * giventalIntegral n z b
  let c := cexp (I * ↑(((n + 1 : ℝ) * s - trace b) * t))
  have he : row x b s t = fun z => c * F (z + fun _ => t) := by
    funext z
    dsimp only [F, c, row, lambdaKernel]
    rw [translate, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have h₁ (i) : z i + t - x i.castSucc = t + (z i - x i.castSucc) := by ring
    have h₂ (i) : x i.succ - (z i + t) = -t + (x i.succ - z i) := by ring
    simp only [Pi.add_apply, h₁, h₂, Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      up, down, trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring_nf
  have h := givental_succ_lambda n x b s
  rw [he, h.2, integral_const_mul, integral_add_right_eq_self]
  exact ⟨(h.1.comp_add_right _).const_mul c, rfl⟩

-- Each absolute coordinate is controlled by its two edges and their top endpoints.
private lemma energy {n : ℕ} (x : TodaState (n + 1)) (z : TodaState n) :
    (∑ i, |z i|) ≤ up x z + down x z + 2 * ∑ i, |x i| := by
  have h (i : Fin (n + 1)) : |z i| ≤ Real.exp (z i - x i.castSucc) +
      Real.exp (x i.succ - z i) + (|x i.castSucc| + |x i.succ|) := by
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp (z i - x i.castSucc),
      Real.add_one_le_exp (x i.succ - z i), Real.exp_pos (z i - x i.castSucc),
      Real.exp_pos (x i.succ - z i), le_abs_self (x i.castSucc), neg_le_abs (x i.succ),
      abs_nonneg (x i.succ), abs_nonneg (x i.castSucc)]
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib] at H
  unfold up down
  linarith only [H, Fin.sum_univ_castSucc (fun i => |x i|), Fin.sum_univ_succ (fun i => |x i|),
    abs_nonneg (x 0), abs_nonneg (x (Fin.last _))]

private def Decay (n : ℕ) (θ : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x b : TodaState n,
  ‖giventalIntegral n x b‖ ≤ Real.exp (C + ε * ∑ i, |x i| - θ * spectralDistance b)

-- The translated weights have positive real coefficients inside the open strip.
private lemma row_bound {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s : ℝ)
    (w : ℂ) (d θ C : ℝ) (hd : 0 < d) (h₁ : 2 * d ≤ (cexp w).re) (h₂ : 2 * d ≤ (cexp (-w)).re)
    (h : ∀ z, ‖giventalIntegral n z b‖ ≤
      Real.exp (C + d * ∑ i, |z i| - θ * spectralDistance b)) (z : TodaState n) :
    ‖row x b s w z‖ ≤ Real.exp (C + 4 * d * ∑ i, |x i| - θ * spectralDistance b) *
      Real.exp (-d * ∑ i, |z i|) := by
  rw [row, norm_mul]
  apply (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)).trans
  simp only [norm_exp, sub_re, add_re, I_re, zero_mul, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, ← Real.exp_add, Real.exp_le_exp]
  have hu : 0 ≤ up x z := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have hv : 0 ≤ down x z := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  linarith only [mul_le_mul_of_nonneg_right h₁ hu, mul_le_mul_of_nonneg_right h₂ hv,
    mul_le_mul_of_nonneg_left (energy x z) hd.le]

private lemma row_cont {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s : ℝ) (w : ℂ) :
    Continuous (row x b s w) := by
  have hg : Continuous (fun z => giventalIntegral n z b) :=
    (givental_kernel_domain n).1.comp (continuous_id.prodMk continuous_const)
  unfold row up down trace
  fun_prop

-- Cauchy's estimate on a smaller disk supplies a common integrable derivative bound.
private lemma row_diff {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s θ : ℝ)
    (ih : Decay n θ) (w : ℂ) (hw : w.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Integrable (row x b s w) ∧ DifferentiableAt ℂ (fun v => ∫ z, row x b s v z) w := by
  have hp : 0 < (cexp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw)
  have hm : 0 < (cexp (-w)).re := by
    rw [Complex.exp_re, neg_im, Real.cos_neg]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hw)
  let d := min (cexp w).re (cexp (-w)).re / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : ∀ᶠ v : ℂ in 𝓝 w, 2 * d < (cexp v).re ∧ 2 * d < (cexp (-v)).re := by
    apply (isOpen_lt continuous_const (show Continuous (fun v : ℂ => (cexp v).re) by fun_prop)
      |>.inter (isOpen_lt continuous_const
        (show Continuous (fun v : ℂ => (cexp (-v)).re) by fun_prop))).mem_nhds
    constructor <;> dsimp [d] <;> linarith [min_le_left (cexp w).re (cexp (-w)).re,
      min_le_right (cexp w).re (cexp (-w)).re]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C, hC⟩ := ih d hd
  let g := fun z : TodaState n => Real.exp (C + 4 * d * ∑ i, |x i| - θ * spectralDistance b) *
    Real.exp (-d * ∑ i, |z i|)
  have hg : Integrable g := GustafsonShiftAux.integrable_exp_sum _ hd
  have hb (v) (hv : v ∈ Metric.ball w r) (z) : ‖row x b s v z‖ ≤ g z :=
    row_bound x b s v d θ C hd (hrU hv).1.le (hrU hv).2.le (fun z => hC z b) z
  let F' := fun v z => (cexp v * ↑(up x z) - cexp (-v) * ↑(down x z)) * (-row x b s v z)
  have hder (z v) : HasDerivAt (fun u => row x b s u z) (F' v z) v := by
    have h := ((((hasDerivAt_id' v).cexp.mul_const (up x z : ℂ)).add
      ((hasDerivAt_id' v).neg.cexp.mul_const (down x z : ℂ))).const_sub
        (I * ↑(s * (trace x - trace z)))).cexp.mul_const (giventalIntegral n z b)
    convert h using 1 <;> simp only [F', row, Pi.neg_apply, Pi.add_apply]; ring
  have hmeas : Continuous (F' w) := by
    have h := row_cont x b s w
    unfold F' up down
    fun_prop
  have hbound (z) (v) (hv : v ∈ Metric.ball w (r / 2)) : ‖F' v z‖ ≤ g z / (r / 2) := by
    rw [← (hder z v).deriv]
    have hdiff : Differentiable ℂ (fun u => row x b s u z) := fun u => (hder z u).differentiableAt
    apply norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hdiff.diffContOnCl
    intro u hu
    apply hb
    rw [Metric.mem_ball] at hv ⊢
    rw [Metric.mem_sphere] at hu
    linarith [dist_triangle u v w]
  have hi := hg.mono' (row_cont x b s w).aestronglyMeasurable
    (ae_of_all _ (hb w (Metric.mem_ball_self hr)))
  refine ⟨hi, ?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w (half_pos hr))
    (Eventually.of_forall fun v => (row_cont x b s v).aestronglyMeasurable)
    hi hmeas.aestronglyMeasurable
    (ae_of_all _ hbound) (hg.div_const _) (ae_of_all _ fun z v _ => hder z v)).2.differentiableAt

-- Continue the real translation identity to the desired fixed imaginary shift.
private lemma shifted {n : ℕ} (x : TodaState (n + 1)) (b : TodaState n) (s θ : ℝ)
    (ih : Decay n θ) (hθ : 0 < θ) (ht : θ < Real.pi / 2) :
    Integrable (row x b s (-I * θ)) ∧
    (∫ z, row x b s (-I * θ) z) = cexp (I * ↑((n + 1 : ℝ) * s - trace b) * (-I * θ)) *
      giventalIntegral (n + 1) x (Fin.snoc b s) := by
  let U := {v : ℂ | -(Real.pi / 2) < v.im ∧ v.im < Real.pi / 2}
  let f := fun v => ∫ z, row x b s v z
  let g := fun v : ℂ => cexp (I * ↑((n + 1 : ℝ) * s - trace b) * v) *
    giventalIntegral (n + 1) x (Fin.snoc b s)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hf : AnalyticOnNhd ℂ f U := (show DifferentiableOn ℂ f U from
    fun v hv => (row_diff x b s θ ih v hv).2.differentiableWithinAt).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U by unfold g; fun_prop).analyticOnNhd hU
  have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hacc : (0 : ℂ) ∈ closure ({v | f v = g v} \ {(0 : ℂ)}) := by
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht'
    refine ⟨?_, by simpa using (show 0 < t from ht').ne'⟩
    simpa only [f, g, mem_ofPred_eq, ofReal_mul, mul_assoc] using (real_row x b s t).2
  have hconv : Convex ℝ U := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  refine ⟨(row_diff x b s θ ih (-I * θ) (by simp [mul_im]; constructor <;> linarith)).1, ?_⟩
  exact hf.eqOn_of_preconnected_of_mem_closure hg hconv.isPreconnected
    (by simp [U, Real.pi_pos]) hacc (show -I * θ ∈ U by simp [U, mul_im]; constructor <;> linarith)

private lemma decay (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (ht : θ < Real.pi / 2) : Decay n θ := by
  induction n with
  | zero =>
    intro ε hε
    refine ⟨0, fun x b => ?_⟩
    rw [givental_rank_one]
    have hd : spectralDistance b = 0 := by
      unfold spectralDistance
      rw [Fin.sum_univ_one, Finset.sum_filter, Fin.sum_univ_one]
      simp
    simp only [norm_exp, I_mul_re, ofReal_im, neg_zero, Real.exp_zero, hd, mul_zero,
      sub_zero, zero_add, Real.one_le_exp_iff]
    positivity
  | succ n ih =>
    intro ε hε
    have hc := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith, ht⟩
    -- Reserve half the damping for integration in z and limit the cost in x.
    let d := min (ε / 4) (Real.cos θ / 2)
    have hd : 0 < d := by dsimp [d]; positivity
    have hd' : 2 * d ≤ Real.cos θ := by dsimp [d]; linarith [min_le_right (ε / 4) (Real.cos θ / 2)]
    obtain ⟨C, hC⟩ := ih d hd
    let T := fun z : TodaState n => Real.exp (-d * ∑ i, |z i|)
    have hT : Integrable T := by
      simpa only [one_mul] using GustafsonShiftAux.integrable_exp_sum (n := n + 1) 1 hd
    let L := ∫ z, T z
    refine ⟨C + L, fun x a => ?_⟩
    obtain ⟨b, s, hb, he, hD, _⟩ := peel (n + 1) a
    rw [he, hD, snoc_dist]
    let w : ℂ := -I * θ
    let P := Real.exp (C + 4 * d * ∑ i, |x i| - θ * spectralDistance b)
    have hp : 2 * d ≤ (cexp w).re := by simpa [w, Complex.exp_re, mul_re, mul_im] using hd'
    have hm : 2 * d ≤ (cexp (-w)).re := by simpa [w, Complex.exp_re, mul_re, mul_im] using hd'
    have hbound (z) : ‖row x b s w z‖ ≤ P * T z :=
      row_bound x b s w d θ C hd hp hm (fun u => hC u b) z
    obtain ⟨hi, heq⟩ := shifted x b s θ ih hθ ht
    have H := (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hT.const_mul P) hbound)
    rw [heq, norm_mul, norm_exp, integral_const_mul] at H
    -- With s maximal, the translation exponent is the sum of the new distances.
    have hsum : (∑ i, |b i - s|) = (n + 1 : ℝ) * s - trace b := by
      simp_rw [abs_sub_comm _ s, abs_of_nonneg (sub_nonneg.mpr (hb _))]
      simp [Finset.sum_sub_distrib, trace]
    rw [hsum, ← mul_le_mul_iff_right₀ (Real.exp_pos _)]
    refine H.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (show L ≤ Real.exp L by
      linarith [Real.add_one_le_exp L]) (show 0 ≤ P from Real.exp_nonneg _))
    simp only [P, ← Real.exp_add, Real.exp_le_exp, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      neg_re, neg_im, mul_im]
    have hx := mul_le_mul_of_nonneg_right
      (show 4 * d ≤ ε by dsimp [d]; linarith [min_le_left (ε / 4) (Real.cos θ / 2)])
      (show 0 ≤ ∑ i, |x i| by positivity)
    linarith only [hx]

/-- Global form of the estimate needed for Astra (13). Reflecting consecutive Λ rows
and translating the lower row gives any spectral rate below π / 2 at arbitrarily small
exponential cost in the spatial variables. -/
theorem givental_mixed_bound (n : ℕ) {θ ε : ℝ} (hθ : 0 < θ) (ht : θ < Real.pi / 2)
    (hε : 0 < ε) : ∃ C : ℝ, ∀ x b : TodaState n, ‖giventalIntegral n x b‖ ≤
      Real.exp (C + ε * ∑ i, |x i| - θ * spectralDistance b) :=
  decay n θ hθ ht ε hε

-- The Baxter exponential absorbs positive growth, leaving the other tail to the tilt.
private lemma endpoint (u r : ℝ) (h : 2 * r ≤ u) (hr : 0 < r) (x v : ℝ) :
    u * v - Real.exp (v - x) + 2 * r*|v| ≤ |(u + 2 * r) * (x + Real.log (u + 2 * r))| := by
  rcases le_total v 0 with hv | hv
  · rw [abs_of_nonpos hv]
    linarith [mul_le_mul_of_nonpos_right h hv, Real.exp_pos (v - x),
      abs_nonneg ((u + 2 * r) * (x + Real.log (u + 2 * r)))]
  · rw [abs_of_nonneg hv]
    have hu : 0 < u + 2 * r := by linarith
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (v - x - Real.log (u + 2 * r))) hu.le
    rw [Real.exp_sub, Real.exp_log hu, div_mul_cancel₀ _ hu.ne'] at he
    linarith only [he, hu, le_abs_self ((u + 2 * r) * (x + Real.log (u + 2 * r)))]

/-- Spatial part of Astra (12)–(13). Taking β equal to α gives the first exchange.
The strict upper bound on β preserves exponential decay at the last coordinate. -/
theorem baxter_spatial_bound (N : ℕ) (x : TodaState (N + 1)) (t y α β : ℝ)
    (hβ : 0 < β) (h : β * (N + 1 : ℝ) < α * (N + 2 : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ u : TodaState (N + 1),
      ‖baxterKernel (N + 1) y x u‖ *
        Real.exp (α * (trace u - (N + 2 : ℝ) * t)) *
        Real.exp ((β - α) * (trace (Fin.init u) - (N + 1 : ℝ) * u (Fin.last (N + 1)))) *
        Real.exp (r * ∑ i, |u i|) ≤ Real.exp (C - r * ∑ i, |u i|) := by
  let v := α * (N + 2 : ℝ) - β * (N + 1 : ℝ)
  let r := min β v / 2
  have hv : 0 < v := sub_pos.mpr h
  have hr : 0 < r := by dsimp [r]; positivity
  let K := fun p z => |(p + 2 * r) * (z + Real.log (p + 2 * r))|
  let j := Fin.last (N + 1)
  refine ⟨r, hr, (∑ i : Fin (N + 1), K β (x i.castSucc)) + K v (x j) - α * (N + 2 : ℝ) * t, ?_⟩
  intro u
  -- The first N + 1 coordinates carry β. The endpoint carries v by trace splitting.
  have H := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (N + 1)) _ =>
    endpoint β r (by dsimp [r]; linarith [min_le_left β v]) hr (x i.castSucc) (u i.castSucc))
  have H' := endpoint v r (by dsimp [r]; linarith [min_le_right β v]) hr (x j) (u j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  have ht : trace u = trace (Fin.init u) + u j := Fin.sum_univ_castSucc _
  have hnon : 0 ≤ ∑ i : Fin (N + 1), Real.exp (x i.succ - u i.castSucc) := by positivity
  simp only [baxterKernel, norm_exp, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, mul_zero, sub_zero, ← Real.exp_add, Real.exp_le_exp, ht]
  rw [Fin.sum_univ_castSucc (fun i => Real.exp (u i - x i)),
    Fin.sum_univ_castSucc (fun i => |u i|)]
  dsimp [trace, Fin.init, K, v, j] at H H' ⊢
  linarith only [H, H', hnon]

end
end PathLaws.Whittaker.MbFubiniAux
