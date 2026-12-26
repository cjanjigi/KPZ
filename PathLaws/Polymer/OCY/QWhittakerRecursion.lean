module

public import PathLaws.Polymer.OCY.QWhittakerLimitBounds
public import PathLaws.Macdonald.RestrictionAux
public import PathLaws.Whittaker.RankOneKernel
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-! # Centered q-Whittaker branching recursion -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY PathLaws.Whittaker
open PathLaws.Macdonald hiding tendsto_qPochhammer
open scoped BigOperators ENNReal Topology Classical

namespace KPZErgodicity.GridTail

noncomputable section

private theorem qWhittaker_interlacing_size_le (N : ℕ) (lam : QPartition (N + 1))
    (mu : QPartition N) (h : Interlaces mu.1 lam.1) : partitionSize mu ≤ partitionSize lam := by
  unfold partitionSize
  rw [Fin.sum_univ_castSucc (f := lam.1)]
  exact (Finset.sum_le_sum fun i _ => (h i).1).trans (Nat.le_add_right _ _)

private theorem qWhittaker_branch_phase (N : ℕ) (τ ε : PositiveTime) (a : ℝ)
    (lam : QPartition (N + 1)) (mu : QPartition N) (h : Interlaces mu.1 lam.1) :
    Complex.exp (-(Complex.I * (τ.1 / ε.1 : ℝ) * (a : ℂ))) *
      Complex.exp (Complex.I * (ε.1 : ℂ) * (a : ℂ)) ^
        (partitionSize lam - partitionSize mu) =
      Complex.exp (Complex.I * (a : ℂ) *
        ((trace (qWhittakerRescale (N + 1) τ ε lam) -
          trace (qWhittakerRescale N τ ε mu) : ℝ) : ℂ)) := by
  -- The rank difference accounts for one copy of the time centering.
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [trace, qWhittaker_rescale_sum,
    Nat.cast_sub (qWhittaker_interlacing_size_le N lam mu h)]
  push_cast
  ring

private theorem qWhittaker_inv_tail (q : QParameter) (m : ℕ) :
    1 / qPochhammerInf q ((q.1 : ℂ) * (q.1 : ℂ) ^ m) =
      qPochhammer q q.1 m / qPochhammerInf q q.1 := by
  have ht (n : ℕ) : qPochhammerInf q ((q.1 : ℂ) ^ (n + 1)) ≠ 0 := by
    apply PathLaws.Macdonald.qPochhammerInf_ne_zero
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero n)
  rw [← pow_succ']
  apply (div_eq_div_iff (ht m) (by simpa only [Nat.zero_add, pow_one] using ht 0)).2
  simpa only [one_mul] using (qPochhammer_mul_tail q m).symm

private theorem qWhittaker_branch_weight (N : ℕ) (q : QParameter)
    (lam : QPartition (N + 1)) (mu : QPartition N) (h : Interlaces mu.1 lam.1) :
    qPochhammerInf q q.1 ^ (N + 1) * macdonaldPsi q zeroT mu.1 lam.1 h =
      ∏ i : Fin (N + 1), qPochhammerInf q q.1 *
        qPochhammer q q.1 (lam.1 i.castSucc - lam.1 i.succ) /
        (qPochhammer q q.1 (lam.1 i.castSucc - mu.1 i) *
          qPochhammer q q.1 (mu.1 i - lam.1 i.succ)) := by
  -- At t = 0 the off-diagonal factors are one. Split the diagonal q-tails.
  unfold macdonaldPsi
  have hcprod : (∏ _ : Fin (N + 1), qPochhammerInf q q.1) =
      qPochhammerInf q q.1 ^ (N + 1) := by simp
  rw [← hcprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single_of_mem i (by simp)]
  · have hc : qPochhammerInf q q.1 ≠ 0 := PathLaws.Macdonald.qPochhammerInf_ne_zero q (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1] using q.2.2)
    simp only [Nat.sub_self, pow_zero, mul_one, zeroT, Complex.ofReal_zero, zero_mul,
      qPochhammerInf_zero, qWhittaker_inv_tail]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_div_div_cancel_right₀ (mul_ne_zero hc hc), one_mul, mul_div_assoc]
  · intro j hj hji
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    have hlt : i < j := lt_of_le_of_ne hij hji.symm
    have hexp : j.val - i.val ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
    simp only [zeroT, Complex.ofReal_zero, zero_pow hexp, mul_zero, qPochhammerInf_zero,
      div_one, one_mul]

/-- The normalization of Borodin–Corwin `epsreceqn`, including the
common translation by the Plancherel time. -/
def centeredP (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) (a : TodaState N) : ℂ :=
  (∏ k : Fin N, ((ε.1 : ℂ) * qPochhammerInf (qWhittakerQ ε) (qWhittakerQ ε).1) ^ (k.val + 1)) *
    Complex.exp (-(Complex.I * (τ.1 / ε.1 : ℝ) * ((∑ j, a j : ℝ) : ℂ))) *
    qWhittakerP N (qWhittakerQ ε) lam (fun j => Complex.exp (Complex.I * (ε.1 : ℂ) * (a j : ℂ)))

/-- The discrete row recursion in Borodin–Corwin `epsreceqn`, with the
exact upper gap from `135` and one mesh factor per lower coordinate. -/
private theorem centeredP_succ (N : ℕ) (τ ε : PositiveTime) (lam : QPartition (N + 1))
    (a : TodaState (N + 1)) :
    centeredP (N + 1) τ ε lam a =
      ∑ d ∈ Finset.range (partitionSize lam + 1),
        let rows := (partitionsOfSize N d).filter (fun mu => Interlaces mu.1 lam.1)
        ∑ mu ∈ rows.attach,
          (ε.1 : ℂ) ^ (N + 1) * centeredP N τ ε mu.1 (fun j => a j.castSucc) *
          Complex.exp (Complex.I * (a (Fin.last (N + 1)) : ℂ) *
            ((trace (qWhittakerRescale (N + 1) τ ε lam) -
              trace (qWhittakerRescale N τ ε mu.1) : ℝ) : ℂ)) *
          ∏ i : Fin (N + 1), qPochhammerInf (qWhittakerQ ε) (qWhittakerQ ε).1 *
            qPochhammer (qWhittakerQ ε) (qWhittakerQ ε).1 (lam.1 i.castSucc - lam.1 i.succ) /
            (qPochhammer (qWhittakerQ ε) (qWhittakerQ ε).1 (lam.1 i.castSucc - mu.1.1 i) *
              qPochhammer (qWhittakerQ ε) (qWhittakerQ ε).1 (mu.1.1 i - lam.1 i.succ)) := by
  classical
  -- Separate the last row using the accepted Macdonald branching theorem.
  rw [centeredP, ← eval_macdonaldPPoly_zero, eval_macdonaldPPoly_branching,
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc (f := a)]
  simp only [Fin.val_castSucc, Fin.val_last, Complex.ofReal_add, mul_add, neg_add,
    Complex.exp_add, Finset.mul_sum, eval_macdonaldPPoly_zero]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro mu _
  -- Match the centered row-trace phase and distribute the factorial normalization.
  have hinterlaces := (Finset.mem_filter.mp mu.2).2
  rw [centeredP, ← qWhittaker_branch_phase N τ ε _ lam mu.1 hinterlaces,
    ← qWhittaker_branch_weight N (qWhittakerQ ε) lam mu.1 hinterlaces, mul_pow]
  ring

/-- The initial row in Borodin–Corwin `epsreceqn` is already the
one-dimensional Fourier phase at every mesh. -/
private theorem centeredP_zero (τ ε : PositiveTime) (lam : QPartition 0) (a : TodaState 0) :
    centeredP 0 τ ε lam a =
      Complex.exp (Complex.I * (a 0 : ℂ) * (qWhittakerRescale 0 τ ε lam 0 : ℂ)) := by
  have hp (z : Fin 1 → ℂ) : qWhittakerP 0 (qWhittakerQ ε) lam z = z 0 ^ lam.1 0 := by
    classical
    simp [qWhittakerP]
  simp only [centeredP, Finset.univ_eq_empty, Finset.prod_empty, one_mul, hp,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [qWhittakerRescale, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, zero_mul, add_zero]
  push_cast
  rw [show (∑ i : Fin 1, (a i : ℂ)) = (a 0 : ℂ) from Fin.sum_univ_one _]
  field_simp [ε.2.ne']
  ring

/-- Distance of a lower coordinate from the upper-row box in Borodin–Corwin `epsreceqnbound`. -/
def boxDistance (R t : ℝ) : ℝ := max 0 (|t| - R)

/-- In Borodin–Corwin `epsreceqnbound`, the two exponential gaps absorb
any polynomial in the distance of a lower entry from the upper-row box.
The same majorant controls the entire mesh cell of each lower entry. -/
theorem row_tail_on_mesh_cell (c : ℝ) (hc : 0 < c) (d : ℕ) :
    ∃ C > 0, ∀ (R a b u t : ℝ), 0 ≤ R → a ≤ R → -R ≤ b → |t - u| ≤ 1 →
      (1 + |u|)^d * Real.exp (-(c * (Real.exp (u - a) + Real.exp (b - u)))) ≤
        C * (1 + R)^d * Real.exp (-boxDistance (R + 1) t) := by
  let D := ((d : ℝ) + 1)^2 / (2 * c)
  refine ⟨Real.exp (c + D), Real.exp_pos _, ?_⟩
  intro R a b u t hR ha hb hcell
  let r := boxDistance R u
  have hr : 0 ≤ r := le_max_left _ _
  have hu : |u| ≤ R + r := by
    have := le_max_right 0 (|u| - R)
    dsimp only [r, boxDistance]
    linarith only [this]
  -- Away from the box at least one gap controls the full distance.
  have henergy : Real.exp r - 1 ≤ Real.exp (u - a) + Real.exp (b - u) := by
    by_cases huR : |u| ≤ R
    · simp only [r, boxDistance, max_eq_left (sub_nonpos.mpr huR), Real.exp_zero, sub_self]
      positivity
    have he : Real.exp r ≤ Real.exp (u - a) + Real.exp (b - u) := by
      rw [show r = |u| - R by exact max_eq_right (sub_nonneg.mpr (le_of_not_ge huR))]
      rcases le_total 0 u with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact (Real.exp_le_exp.mpr (sub_le_sub_left ha _)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos hneg]
        exact (Real.exp_le_exp.mpr (by linarith only [hb])).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact (sub_le_self _ zero_le_one).trans he
  have hshift : boxDistance (R + 1) t ≤ r := by
    apply max_le hr
    have ht : |t| ≤ |u| + 1 := calc
      |t| = |(t - u) + u| := by rw [sub_add_cancel]
      _ ≤ |t - u| + |u| := abs_add_le ..
      _ ≤ |u| + 1 := by linarith only [hcell]
    linarith only [ht, hu]
  -- The exponential of the distance absorbs the polynomial, uniformly in the mesh.
  have hlinear : ((d : ℝ) + 1) * r ≤ c * (r^2 / 2) + D := by
    have heq : c * (r^2 / 2) + D - ((d : ℝ) + 1) * r =
        (c * r - ((d : ℝ) + 1))^2 / (2 * c) := by
      dsimp only [D]
      field_simp [hc.ne'];
      ring
    exact sub_nonneg.mp (heq ▸ div_nonneg (sq_nonneg _) (by positivity))
  have hquad : r^2 / 2 ≤ Real.exp r := by
    have h := Real.pow_div_factorial_le_exp r hr 2
    norm_num [Nat.factorial] at h
    exact h
  have hpoly : (1 + |u|)^d ≤ (1 + R)^d * Real.exp ((d : ℝ) * r) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (1 + R) * (1 + r) := by nlinarith only [hu, mul_nonneg hR hr]
      _ ≤ (1 + R) * Real.exp r :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp r)
          (by positivity)
  calc
    _ ≤ ((1 + R)^d * Real.exp ((d : ℝ) * r)) *
        Real.exp (-(c * (Real.exp (u - a) + Real.exp (b - u)))) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ ≤ (1 + R)^d * Real.exp (c + D - boxDistance (R + 1) t) := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [hlinear, hshift, mul_le_mul_of_nonneg_left hquad hc.le,
        mul_le_mul_of_nonneg_left henergy hc.le]
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring

/-- The plateau and the two translated exponential tails give the
integrable one-dimensional comparison used in `epsreceqnbound`. -/
theorem integrable_box_tail (R : ℝ) :
    Integrable (fun t => Real.exp (-boxDistance R t)) := by
  apply ((integrable_exp_neg_mul_abs 1 zero_lt_one).const_mul (Real.exp R)).mono'
  · have hcont : Continuous (fun t => Real.exp (-boxDistance R t)) := by
      unfold boxDistance
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact (neg_le_neg (le_max_right 0 (|t| - R))).trans_eq (by ring)

/-- A mesh-cell comparison for the sum in Borodin–Corwin `epsreceqnbound`.
Each cell contributes its exact volume, independently of the offset. -/
private theorem finite_mesh_sum_le_integral {ι κ : Type*} [Fintype ι]
    (h : ℝ) (hh : 0 < h) (offset : ι → ℝ) (s : Finset κ)
    (index : κ → ι → ℤ) (hindex : Set.InjOn index (↑s : Set κ))
    (f : κ → ℝ) (G : (ι → ℝ) → ℝ) (hG : Integrable G)
    (hG₀ : ∀ t, 0 ≤ G t)
    (hdom : ∀ k ∈ s, ∀ t : ι → ℝ,
      (∀ i, offset i + h * index k i ≤ t i ∧ t i < offset i + h * index k i + h) → f k ≤ G t) :
    h ^ Fintype.card ι * (∑ k ∈ s, f k) ≤ ∫ t, G t := by
  classical
  let x (k : κ) (i : ι) := offset i + h * index k i
  let cell (k : κ) := Set.pi Set.univ fun i => Ico (x k i) (x k i + h)
  have hmeas (k : κ) : MeasurableSet (cell k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  -- Distinct integer indices have disjoint half-open cells.
  have hdisj : Set.Pairwise (↑s : Set κ) (fun k l => Disjoint (cell k) (cell l)) := by
    intro k hks l hls hkl
    apply Set.disjoint_left.mpr
    intro t hk hl
    apply hkl
    apply hindex hks hls
    funext i
    have hk' := hk i (Set.mem_univ i)
    have hl' := hl i (Set.mem_univ i)
    change x k i ≤ t i ∧ t i < x k i + h at hk'
    change x l i ≤ t i ∧ t i < x l i + h at hl'
    have hstrict {m n : κ} (hle : index m i < index n i) : x m i + h ≤ x n i := by
      have hm : (index m i : ℝ) + 1 ≤ (index n i : ℝ) := by
        exact_mod_cast (show index m i + 1 ≤ index n i by omega)
      dsimp only [x]
      linarith only [mul_le_mul_of_nonneg_left hm hh.le]
    exact le_antisymm
      (le_of_not_gt fun hlt => (not_lt_of_ge ((hstrict hlt).trans hk'.1)) hl'.2)
      (le_of_not_gt fun hlt => (not_lt_of_ge ((hstrict hlt).trans hl'.1)) hk'.2)
  -- Integrate the lower bound on every cell and sum over the disjoint union.
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ s, ∫ t in cell k, G t := by
      apply Finset.sum_le_sum
      intro k hk
      have hvol : (volume (cell k)).toReal = h ^ Fintype.card ι := by
        rw [show cell k = _ from rfl, Real.volume_pi_Ico_toReal (fun i => le_add_of_nonneg_right hh.le)]
        simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ]
      have hfinite : volume (cell k) < ∞ := by
        rw [show cell k = _ from rfl, Real.volume_pi_Ico]
        exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
      have hmono := setIntegral_mono_on (integrableOn_const hfinite.ne)
        hG.integrableOn (hmeas k) (fun t ht =>
          hdom k hk t (fun i => ht i (Set.mem_univ i)))
      rwa [setIntegral_const, measureReal_def, hvol, smul_eq_mul] at hmono
    _ = ∫ t in ⋃ k ∈ s, cell k, G t :=
      (integral_biUnion_finset s (fun k _ => hmeas k) hdisj
        (fun _ _ => hG.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hG (ae_of_all _ hG₀)

/-- The integral of the mesh majorant in `epsreceqnbound` grows at most
linearly with the upper-row radius. Both tail integrals have their guards. -/
private theorem box_tail_integral_le (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun t => Real.exp (-boxDistance R t)) ∧
      Integrable (fun t : ℝ => Real.exp (-|t|)) ∧
      (∫ t, Real.exp (-boxDistance R t)) ≤
        2 * R + 2 * (∫ t : ℝ, Real.exp (-|t|)) := by
  let g (t : ℝ) := Real.exp (-|t|)
  have hg : Integrable g := by
    simpa only [g, neg_one_mul] using integrable_exp_neg_mul_abs 1 zero_lt_one
  have h₁ := measurePreserving_add_right (volume : Measure ℝ) R
  have h₂ := measurePreserving_add_right (volume : Measure ℝ) (-R)
  let p := (Icc (-R) R).indicator (fun _ => (1 : ℝ))
  have hp : Integrable p :=
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-R) R))
      |>.integrable_indicator measurableSet_Icc
  have hpint : ∫ t, p t = 2 * R := by
    simp only [p]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
      smul_eq_mul, mul_one, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle (t : ℝ) : Real.exp (-boxDistance R t) ≤ p t + g (t + R) + g (t + -R) := by
    by_cases ht : t ∈ Icc (-R) R
    · simp only [p, Set.indicator_of_mem ht]
      exact ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    simp only [p, Set.indicator_of_notMem ht, zero_add]
    rcases lt_or_ge t (-R) with hlt | hlo
    · have ht₀ : t ≤ 0 := by linarith only [hlt, hR]
      have heq : boxDistance R t = |t + R| := by
        rw [boxDistance, abs_of_nonpos ht₀, abs_of_nonpos (by linarith : t + R ≤ 0),
          max_eq_right (by linarith)]
        ring
      rw [heq]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · have hhi : R < t := lt_of_not_ge fun h => ht ⟨hlo, h⟩
      have ht₀ : 0 ≤ t := hR.trans hhi.le
      have heq : boxDistance R t = |t + -R| := by
        rw [boxDistance, abs_of_nonneg ht₀, abs_of_nonneg (by linarith : 0 ≤ t + -R),
          max_eq_right (by linarith)]
        ring
      rw [heq]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hint := integrable_box_tail R
  have hgi₁ : Integrable (fun t => g (t + R)) := h₁.integrable_comp_of_integrable hg
  have hgi₂ : Integrable (fun t => g (t + -R)) := h₂.integrable_comp_of_integrable hg
  refine ⟨hint, hg, (integral_mono hint ((hp.add hgi₁).add hgi₂) hle).trans_eq ?_⟩
  calc
    _ = (∫ t, p t + g (t + R)) + (∫ t, g (t + -R)) := integral_add (hp.add hgi₁) hgi₂
    _ = (∫ t, p t) + (∫ t, g (t + R)) + (∫ t, g (t + -R)) :=
      congrArg (· + (∫ t, g (t + -R))) (integral_add hp hgi₁)
    _ = _ := by rw [hpint, integral_add_right_eq_self, integral_add_right_eq_self]; ring

/-- The upper-gap branching weight of Borodin–Corwin `135` normalized as in `epsreceqn`. -/
def centeredWeight (N : ℕ) (ε : PositiveTime)
    (lam : QPartition (N + 1)) (mu : QPartition N) : ℂ :=
  let q := qWhittakerQ ε
  ∏ i : Fin (N + 1), qPochhammerInf q q.1 *
    qPochhammer q q.1 (lam.1 i.castSucc - lam.1 i.succ) /
    (qPochhammer q q.1 (lam.1 i.castSucc - mu.1 i) *
      qPochhammer q q.1 (mu.1 i - lam.1 i.succ))

/-- The finite row sum in Borodin–Corwin `epsreceqnbound` takes polynomial
bounds on the lower row to polynomial bounds on the upper row, uniformly
over mesh sizes at most one. -/
private theorem finite_row_sum_polynomial (N d : ℕ) :
    ∃ C > 0, ∀ (τ ε : PositiveTime), ε.1 ≤ 1 →
      ∀ (lam : QPartition (N + 1)) (s : Finset (QPartition N)) (f : QPartition N → ℂ) (A : ℝ),
        (∀ mu ∈ s, ∀ i, mu.1 i ≤ lam.1 i.castSucc ∧ lam.1 i.succ ≤ mu.1 i) →
        0 ≤ A →
      (∀ mu ∈ s, ‖f mu‖ ≤ A * ∏ i, (1 + |qWhittakerRescale N τ ε mu i|)^d) →
      ε.1 ^ (N + 1) * (∑ mu ∈ s, ‖f mu‖ * ‖centeredWeight N ε lam mu‖) ≤
        A * C * (1 + ‖qWhittakerRescale (N + 1) τ ε lam‖)^((d + 1) * (N + 1)) := by
  let c := Real.exp (-1) / 2
  obtain ⟨B, hB, htail⟩ := row_tail_on_mesh_cell c (by dsimp only [c]; positivity) d
  let J := ∫ t : ℝ, Real.exp (-|t|)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(B * (2 + 2 * J))^(N + 1), by positivity, ?_⟩
  intro τ ε hε lam s f A hs hA hf
  let x := qWhittakerRescale (N + 1) τ ε lam
  let R := ‖x‖
  let offset (i : Fin (N + 1)) := -(ε.1 * (τ.1 / ε.1 ^ 2)) +
    ((N : ℝ) - 2 * i.val) * Real.log ε.1
  let index (mu : QPartition N) (i : Fin (N + 1)) := (mu.1 i : ℤ)
  have hindex : Set.InjOn index (↑s : Set (QPartition N)) := by
    intro mu _ ku _ h
    apply Subtype.ext
    funext i
    exact Int.ofNat_inj.mp (congrFun h i)
  have hpoint (mu : QPartition N) (i : Fin (N + 1)) :
      offset i + ε.1 * index mu i = qWhittakerRescale N τ ε mu i := by
    simp only [offset, index, Int.cast_natCast, qWhittakerRescale]
    ring
  -- Extend the comparison from the lattice vertex to its whole cell.
  let G (t : TodaState N) := A * (B * (1 + R)^d)^(N + 1) *
    ∏ i, Real.exp (-boxDistance (R + 1) (t i))
  obtain ⟨hgi, _, hgi_le⟩ := box_tail_integral_le (R + 1) (by positivity)
  have hG : Integrable G :=
    (Integrable.fintype_prod (fun _ => hgi)).const_mul _
  have hmesh := finite_mesh_sum_le_integral ε.1 ε.2 offset s index hindex
    (fun mu => ‖f mu‖ * ‖centeredWeight N ε lam mu‖) G hG (fun _ => by dsimp only [G]; positivity)
  simp only [Fintype.card_fin] at hmesh
  refine (hmesh ?_).trans ?_
  · intro mu hm t ht
    let y := qWhittakerRescale N τ ε mu
    let E (i : Fin (N + 1)) := Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)
    have hw : ‖centeredWeight N ε lam mu‖ ≤ ∏ i, Real.exp (-(c * E i)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      exact norm_qWhittaker_skew_row_le N τ ε hε lam mu (hs mu hm)
    have hentry (i : Fin (N + 1)) : (1 + |y i|)^d * Real.exp (-(c * E i)) ≤
        B * (1 + R)^d * Real.exp (-boxDistance (R + 1) (t i)) := by
      apply htail R (x i.castSucc) (x i.succ) (y i) (t i) (norm_nonneg _)
        ((abs_le.mp (norm_le_pi_norm x i.castSucc)).2)
        ((abs_le.mp (norm_le_pi_norm x i.succ)).1)
      have hi := ht i
      rw [hpoint] at hi
      exact abs_le.mpr ⟨by linarith only [hi.1], by linarith only [hi.2, hε]⟩
    calc
      _ ≤ (A * ∏ i, (1 + |y i|)^d) * ∏ i, Real.exp (-(c * E i)) :=
        mul_le_mul (hf mu hm) hw (norm_nonneg _) (by positivity)
      _ ≤ G t := by
        have hBprod : (∏ _ : Fin (N + 1), B * (1 + R)^d) = (B * (1 + R)^d)^(N + 1) := by simp
        dsimp only [G]
        rw [mul_assoc, ← Finset.prod_mul_distrib, ← hBprod]
        conv_rhs => rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hentry i)) hA
  -- Product integration and the one-dimensional plateau estimate give polynomial growth.
  -- Product integration and the one-dimensional plateau estimate give polynomial growth.
  · simp only [G, integral_const_mul]
    rw [integral_fintype_prod_volume_eq_pow (ι := Fin (N + 1))
      (fun t => Real.exp (-boxDistance (R + 1) t)), Fintype.card_fin]
    have hlinear : (∫ t, Real.exp (-boxDistance (R + 1) t)) ≤ (2 + 2 * J) * (1 + R) := by
      exact hgi_le.trans (by nlinarith only [mul_nonneg hJ (norm_nonneg x)])
    calc
      _ ≤ (A * (B * (1 + R)^d)^(N + 1)) * ((2 + 2 * J) * (1 + R))^(N + 1) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hlinear _)
          (by positivity)
      _ = _ := by
        simp only [mul_pow, pow_mul, pow_succ]
        ring

/-- The interlacing lower rows in Borodin–Corwin `epsreceqn`, grouped by degree. -/
def lowerRows (N : ℕ) (lam : QPartition (N + 1)) : Finset (QPartition N) :=
  (Finset.range (partitionSize lam + 1)).biUnion fun d =>
    (partitionsOfSize N d).filter (fun mu => Interlaces mu.1 lam.1)

/-- Membership in the lower-row sum of `epsreceqn` supplies both interlacing inequalities. -/
theorem interlaces_of_mem_lowerRows (N : ℕ) (lam : QPartition (N + 1))
    (mu : QPartition N) (h : mu ∈ lowerRows N lam) : Interlaces mu.1 lam.1 := by
  obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp h
  exact (Finset.mem_filter.mp hm).2

/-- The row recursion in `epsreceqn` indexed by its lower partitions,
using the disjoint degree fibres in `MacSymFnSec`. -/
theorem centeredP_succ_lowerRows (N : ℕ) (τ ε : PositiveTime)
    (lam : QPartition (N + 1)) (a : TodaState (N + 1)) :
    centeredP (N + 1) τ ε lam a = (ε.1 : ℂ) ^ (N + 1) *
      ∑ mu ∈ lowerRows N lam,
        centeredP N τ ε mu (fun j => a j.castSucc) *
        Complex.exp (Complex.I * (a (Fin.last (N + 1)) : ℂ) *
          ((trace (qWhittakerRescale (N + 1) τ ε lam) -
            trace (qWhittakerRescale N τ ε mu) : ℝ) : ℂ)) *
        centeredWeight N ε lam mu := by
  let s (d : ℕ) := (partitionsOfSize N d).filter (fun mu => Interlaces mu.1 lam.1)
  have hd : (↑(Finset.range (partitionSize lam + 1)) : Set ℕ).Pairwise
      (fun d e => Disjoint (s d) (s e)) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro mu hmd hme
    exact hde ((mem_partitionsOfSize.mp (Finset.mem_filter.mp hmd).1).symm.trans
      (mem_partitionsOfSize.mp (Finset.mem_filter.mp hme).1))
  rw [show lowerRows N lam = (Finset.range (partitionSize lam + 1)).biUnion s from rfl,
    Finset.sum_biUnion hd, Finset.mul_sum]
  rw [centeredP_succ]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum, ← Finset.sum_attach (s d)]
  apply Finset.sum_congr rfl
  intro mu _
  dsimp only [centeredWeight]
  ring

private theorem one_add_norm_le_prod {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    1 + ‖x‖ ≤ ∏ j, (1 + |x j|) := by
  let p := ∏ j, (1 + |x j|)
  have hp : 1 ≤ p := Finset.one_le_prod₀ (fun i _ => le_add_of_nonneg_right (abs_nonneg (x i)))
  have hx : ‖x‖ ≤ p - 1 := (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hp)).mpr fun i => by
    have hi : 1 + |x i| ≤ p := (Finset.le_prod_max_one (Finset.mem_univ i)
      (fun j => 1 + |x j|)).trans_eq (Finset.prod_congr rfl fun _ _ => max_eq_left (le_add_of_nonneg_right (abs_nonneg _)))
    rw [Real.norm_eq_abs]
    linarith only [hi]
  linarith only [hx]

/-- The polynomial part of Borodin–Corwin `qwhitconvTHM`, part 1, is
uniform over real spectral rows, mesh at most one and Plancherel time. -/
theorem centeredP_polynomial (N : ℕ) :
    ∃ A > 0, ∃ d : ℕ, ∀ (τ ε : PositiveTime), ε.1 ≤ 1 →
      ∀ (lam : QPartition N) (a : TodaState N),
        ‖centeredP N τ ε lam a‖ ≤ A * ∏ i, (1 + |qWhittakerRescale N τ ε lam i|)^d := by
  induction N with
  | zero =>
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro τ ε _ lam a
    simp [centeredP_zero, Complex.norm_exp, Complex.mul_re]
  | succ N ih =>
    obtain ⟨A, hA, d, hpoly⟩ := ih
    obtain ⟨C, hC, hsum⟩ := finite_row_sum_polynomial N d
    refine ⟨A * C, mul_pos hA hC, (d + 1) * (N + 1), ?_⟩
    intro τ ε hε lam a
    let s := lowerRows N lam
    let f := fun mu => centeredP N τ ε mu (fun i => a i.castSucc)
    let x := qWhittakerRescale (N + 1) τ ε lam
    let d' := (d + 1) * (N + 1)
    have hb := hsum τ ε hε lam s f A
      (fun mu hm => interlaces_of_mem_lowerRows N lam mu hm) hA.le
      (fun mu _ => hpoly τ ε hε mu (fun i => a i.castSucc))
    -- The unit-modulus spectral phase drops out of the triangle inequality.
    rw [centeredP_succ_lowerRows, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ε.2]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ε.2.le _)).trans ?_
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    refine hb.trans ?_
    rw [Finset.prod_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_add_norm_le_prod x) d') (mul_nonneg hA.le hC.le)

/-- The initial case of the moving-row limit in Borodin–Corwin
`qwhitconvTHM` follows from the exact rank-one phases. -/
theorem tendsto_centeredP_zero (τ : PositiveTime)
    (lam : PositiveTime → QPartition 0) (a : PositiveTime → TodaState 0)
    (x b : TodaState 0)
    (hx : Tendsto (fun ε => qWhittakerRescale 0 τ ε (lam ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 x))
    (ha : Tendsto a (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 b)) :
    Tendsto (fun ε => centeredP 0 τ ε (lam ε) (a ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (giventalIntegral 0 x b)) := by
  simp only [centeredP_zero, givental_rank_one, Complex.ofReal_mul, mul_assoc]
  have h := (tendsto_pi_nhds.1 ha 0).mul (tendsto_pi_nhds.1 hx 0)
  simpa only [Complex.ofReal_mul, Function.comp_def] using
    (Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_mul Complex.I))

end

end KPZErgodicity.GridTail
