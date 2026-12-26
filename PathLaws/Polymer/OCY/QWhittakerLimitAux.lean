module

public import PathLaws.Polymer.OCY.QWhittakerLimitDefs
public import PathLaws.Macdonald.QPochhammer
public import PathLaws.Polymer.OCY.OcyQGammaProductLimit
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.AtTopBotIxx

@[expose] public section

/-! # The real q-Laplace test and branching factors under the Plancherel scaling -/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
open PathLaws.Macdonald (qPochhammer_mul_tail qPochhammerInf_ofReal_bounds)

noncomputable section

/-- The finite products in BCF `deteqn` converge for `0 < q < 1` and every argument. -/
theorem tendsto_qPochhammer (q : QParameter) (a : ℂ) :
    Tendsto (qPochhammer q a) atTop (𝓝 (qPochhammerInf q a)) :=
  PathLaws.Macdonald.tendsto_qPochhammer q a

private theorem exists_pos_real_qPochhammer (q : QParameter) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ qPochhammer q q.1 n = (r : ℂ) := by
  refine ⟨∏ k ∈ Finset.range n, (1 - q.1 ^ (k + 1)), ?_, ?_⟩
  · exact Finset.prod_pos fun k _ => sub_pos.mpr
      (pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero k))
  · simp only [qPochhammer, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_pow, pow_succ']

/-- The shifted q-Pochhammer product in Borodin–Corwin `qfactProp` is a positive real. -/
theorem exists_pos_real_qPochhammerInf_power (q : QParameter) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ qPochhammerInf q ((q.1 : ℂ) ^ (n + 1)) = (r : ℂ) := by
  have ha : q.1 ^ (n + 1) ∈ Ico 0 1 :=
    ⟨pow_nonneg q.2.1.le _, pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero n)⟩
  obtain ⟨hcast, hlower, -⟩ := qPochhammerInf_ofReal_bounds q ha
  rw [Complex.ofReal_pow] at hcast hlower
  exact ⟨_, (Real.exp_pos _).trans_le hlower, hcast⟩

/-- The single q-factorial limit underlying Borodin–Corwin `qfactProp` and
`Skewlemma`. The limiting exponent is the omitted geometric tail. -/
theorem tendsto_qPochhammer_q_div (d : PositiveTime → ℕ) (c : ℝ)
    (hscaled : Tendsto
      (fun ε : PositiveTime => (qWhittakerQ ε).1 ^ (d ε + 1) / (1 - (qWhittakerQ ε).1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 c)) :
    Tendsto (fun ε : PositiveTime => qPochhammer (qWhittakerQ ε) (qWhittakerQ ε).1 (d ε) /
      qPochhammerInf (qWhittakerQ ε) (qWhittakerQ ε).1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (Real.exp c : ℂ)) := by
  let l := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  let q := qWhittakerQ
  let a := fun ε => (q ε).1 ^ (d ε + 1)
  have hε : Tendsto (Subtype.val : PositiveTime → ℝ) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun ε => (q ε).1) l (𝓝 1) := by
    simpa only [q, qWhittakerQ, neg_zero, Real.exp_zero] using hε.neg.rexp
  have hδ (ε : PositiveTime) : 1 - (q ε).1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (q ε).2.2)
  have ha : Tendsto a l (𝓝 0) := by
    simpa only [a, q, sub_self, mul_zero, div_mul_cancel₀ _ (hδ _)] using
      hscaled.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)
  have hb (ε : PositiveTime) := qPochhammerInf_ofReal_bounds (q ε)
    (a := a ε) ⟨pow_nonneg (q ε).2.1.le _, pow_lt_one₀ (q ε).2.1.le (q ε).2.2 (by omega)⟩
  -- Squeeze the infinite tail between two exponentials with the same limit.
  have hl := (hscaled.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ha)
    (sub_ne_zero.mpr one_ne_zero)).neg.rexp
  have htail : Tendsto (fun ε => (qPochhammerInf (q ε) (a ε : ℂ)).re) l
      (𝓝 (Real.exp (-c))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hscaled.neg.rexp
      (fun ε => (hb ε).2.1) (fun ε => (hb ε).2.2)
    simpa only [Pi.div_apply, sub_zero, div_one] using hl
  have hc := ((Complex.continuous_ofReal.tendsto _).comp htail).congr (fun ε => (hb ε).1.symm)
  -- The finite factorial divided by the complete product is the inverse tail.
  convert hc.inv₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) using 1
  · funext ε
    obtain ⟨r, hr, hfin⟩ := exists_pos_real_qPochhammer (q ε) (d ε)
    have hne : qPochhammer (q ε) (q ε).1 (d ε) ≠ 0 :=
      hfin.symm ▸ Complex.ofReal_ne_zero.mpr hr.ne'
    change qPochhammer (q ε) (q ε).1 (d ε) / qPochhammerInf (q ε) (q ε).1 =
      (qPochhammerInf (q ε) (a ε : ℂ))⁻¹
    simp only [a, Complex.ofReal_pow]
    rw [← qPochhammer_mul_tail (q ε) (d ε), div_mul_eq_div_div, div_self hne, one_div]
  · rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]

/-- The single interlacing factor in Borodin–Corwin `PlambdaAeqn` and
`Skewlemma`. The two lower gaps each contribute an exponential, and
their sum contributes a normalized factorial tending to one. -/
theorem tendsto_qWhittaker_skew_factor
    (d₁ d₂ : PositiveTime → ℕ) (a₁ a₂ : ℝ)
    (h₁ : Tendsto
      (fun ε => (qWhittakerQ ε).1 ^ (d₁ ε + 1) / (1 - (qWhittakerQ ε).1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 a₁))
    (h₂ : Tendsto
      (fun ε => (qWhittakerQ ε).1 ^ (d₂ ε + 1) / (1 - (qWhittakerQ ε).1))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 a₂)) :
    Tendsto (fun ε : PositiveTime =>
      let q := qWhittakerQ ε
      qPochhammerInf q q.1 * qPochhammer q q.1 (d₁ ε + d₂ ε) /
        (qPochhammer q q.1 (d₁ ε) * qPochhammer q q.1 (d₂ ε)))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (Real.exp (-(a₁ + a₂)) : ℂ)) := by
  let l : Filter PositiveTime := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hε : Tendsto (Subtype.val : PositiveTime → ℝ) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun ε => (qWhittakerQ ε).1) l (𝓝 1) := by
    simpa only [qWhittakerQ, neg_zero, Real.exp_zero] using hε.neg.rexp
  -- The combined gap brings one extra factor of the vanishing parameter 1 - q.
  have hgap : Tendsto (fun ε =>
      (qWhittakerQ ε).1 ^ (d₁ ε + d₂ ε + 1) / (1 - (qWhittakerQ ε).1)) l (𝓝 0) := by
    have hscale := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    have h := (h₁.mul h₂).mul (hscale.div hq one_ne_zero)
    rw [sub_self, zero_div, mul_zero] at h
    refine h.congr fun ε => ?_
    have hq₀ := (qWhittakerQ ε).2.1.ne'
    have hq₁ : 1 - (qWhittakerQ ε).1 ≠ 0 := sub_ne_zero.mpr (qWhittakerQ ε).2.2.ne'
    simp only [Pi.div_apply, pow_add, pow_one]
    field_simp [hq₀, hq₁]
  -- Divide the three convergent normalized factorials before cancelling the common product.
  have h := (tendsto_qPochhammer_q_div (fun ε => d₁ ε + d₂ ε) 0 hgap).div
    ((tendsto_qPochhammer_q_div d₁ a₁ h₁).mul (tendsto_qPochhammer_q_div d₂ a₂ h₂))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))
  rw [Real.exp_zero, Complex.ofReal_one, ← Complex.ofReal_mul, ← Real.exp_add,
    one_div, ← Complex.ofReal_inv, ← Real.exp_neg] at h
  refine h.congr fun ε => ?_
  obtain ⟨r, hr, er⟩ := exists_pos_real_qPochhammerInf_power (qWhittakerQ ε) 0
  rw [Nat.zero_add, pow_one] at er
  obtain ⟨s₁, hs₁, es₁⟩ := exists_pos_real_qPochhammer (qWhittakerQ ε) (d₁ ε)
  obtain ⟨s₂, hs₂, es₂⟩ := exists_pos_real_qPochhammer (qWhittakerQ ε) (d₂ ε)
  simp only [Pi.div_apply, er, es₁, es₂]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hs₁.ne',
    Complex.ofReal_ne_zero.mpr hs₂.ne']

/-- The exact branching coefficient of Borodin–Corwin `135` retains half
the decay from each denominator gap in `unifupperboundLemma`. The upper-gap
factorial is bounded above by either of the two lower-gap factorials. -/
theorem norm_qWhittaker_skew_factor_le (q : QParameter) (d₁ d₂ : ℕ) :
    ‖qPochhammerInf q q.1 * qPochhammer q q.1 (d₁ + d₂) /
        (qPochhammer q q.1 d₁ * qPochhammer q q.1 d₂)‖ ≤
      Real.exp (-((q.1 ^ (d₁ + 1) + q.1 ^ (d₂ + 1)) / (2 * (1 - q.1)))) := by
  let F := fun d => ‖qPochhammer q q.1 d‖
  let D := ‖qPochhammerInf q q.1‖
  let a := fun d : ℕ => q.1 ^ (d + 1)
  have hF (d : ℕ) : 0 < F d := by
    obtain ⟨r, hr, er⟩ := exists_pos_real_qPochhammer q d
    simpa only [F, er, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr
  have hmono : Antitone F := by
    have hprod (d : ℕ) : F d = ∏ k ∈ Finset.range d, (1 - q.1 ^ (k + 1)) := by
      dsimp only [F]
      rw [show qPochhammer q q.1 d = ((∏ k ∈ Finset.range d, (1 - q.1 ^ (k + 1)) : ℝ) : ℂ) by
        simp only [qPochhammer, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_pow, pow_succ']]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ =>
        sub_nonneg.mpr (pow_le_one₀ q.2.1.le q.2.2.le))]
    intro d e hde
    simp only [hprod]
    apply Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hde)
    · exact fun k _ => sub_nonneg.mpr (pow_le_one₀ q.2.1.le q.2.2.le)
    · exact fun k _ _ => sub_le_self _ (pow_nonneg q.2.1.le _)
  -- Removing a finite factorial leaves the corresponding tail product.
  have htail (d : ℕ) : D / F d ≤ Real.exp (-(a d / (1 - q.1))) := by
    have ha : a d ∈ Ico (0 : ℝ) 1 :=
      ⟨pow_nonneg q.2.1.le _, pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero d)⟩
    obtain ⟨hr, hlow, hupp⟩ := qPochhammerInf_ofReal_bounds q ha
    have he := congrArg norm (qPochhammer_mul_tail q d)
    rw [norm_mul, ← Complex.ofReal_pow] at he
    change F d * ‖qPochhammerInf q (a d : ℂ)‖ = D at he
    rw [← he, mul_div_cancel_left₀ _ (hF d).ne', hr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((Real.exp_pos _).trans_le hlow)]
    exact hupp
  -- Use each upper bound once and take the square root of their product.
  let W := D * F (d₁ + d₂) / (F d₁ * F d₂)
  have hW (d e : ℕ) (hde : F (d₁ + d₂) ≤ F e)
      (hprod : F d₁ * F d₂ = F d * F e) : W ≤ D / F d := by
    dsimp only [W]
    rw [hprod]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hde (norm_nonneg _))
      (mul_nonneg (hF d).le (hF e).le)).trans_eq (by
        rw [mul_div_mul_right _ _ (hF e).ne'])
  have h₁ := (hW d₁ d₂ (hmono (Nat.le_add_left d₂ d₁)) rfl).trans (htail d₁)
  have h₂ := (hW d₂ d₁ (hmono (Nat.le_add_right d₁ d₂)) (mul_comm ..)).trans (htail d₂)
  simp only [norm_div, norm_mul]
  change W ≤ _
  apply le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le
  calc
    W ^ 2 ≤ Real.exp (-(a d₁ / (1 - q.1))) * Real.exp (-(a d₂ / (1 - q.1))) := by
      rw [pow_two]
      exact mul_le_mul h₁ h₂ (by dsimp [W, D, F]; positivity) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      change -(a d₁ / (1 - q.1)) + -(a d₂ / (1 - q.1)) =
        (2 : ℝ) * -((a d₁ + a d₂) / (2 * (1 - q.1)))
      field_simp [sub_ne_zero.mpr q.2.2.ne']
      ring

private theorem qPochhammerInf_neg_real_inv_bounds (q : QParameter) {a : ℝ} (ha : 0 ≤ a) :
    let v := ((qPochhammerInf q (-(a : ℂ)))⁻¹).re
    Real.exp (-(a / (1 - q.1))) ≤ v ∧
      v ≤ Real.exp (-(a / (1 - q.1) / (1 + a))) := by
  let b : ℕ → ℝ := fun k => a * q.1 ^ k
  have hb (k : ℕ) : 0 ≤ b k := mul_nonneg ha (pow_nonneg q.2.1.le _)
  have hb_le (k : ℕ) : b k ≤ a :=
    mul_le_of_le_one_right ha (pow_le_one₀ q.2.1.le q.2.2.le)
  have hb_sum : HasSum b (a / (1 - q.1)) := by
    simpa only [b, div_eq_mul_inv] using (hasSum_geometric_of_lt_one q.2.1.le q.2.2).mul_left a
  have hlog (k : ℕ) : 0 < 1 + b k := by linarith [hb k]
  have hlogs := Real.summable_log_one_add_of_summable hb_sum.summable
  -- The reciprocal product is the exponential of a convergent negative log sum.
  have hp := Real.hasProd_of_hasSum_log hlog hlogs.hasSum
  have hc : HasProd (fun k : ℕ => 1 - (-(a : ℂ)) * (q.1 : ℂ) ^ k)
      (Real.exp (∑' k : ℕ, Real.log (1 + b k)) : ℂ) := by
    have hp_cast := hp.map (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal
    change HasProd (fun k => ((1 + b k : ℝ) : ℂ))
      (Real.exp (∑' k : ℕ, Real.log (1 + b k)) : ℂ) at hp_cast
    simpa only [b, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, sub_neg_eq_add, neg_mul] using hp_cast
  simp only [qPochhammerInf, hc.tprod_eq, ← Complex.ofReal_inv, Complex.ofReal_re,
    ← Real.exp_neg]
  -- Compare each logarithm with its linear upper and lower bounds.
  have hlower (k : ℕ) : b k / (1 + a) ≤ Real.log (1 + b k) := by
    calc
      b k / (1 + a) ≤ b k / (1 + b k) :=
        div_le_div_of_nonneg_left (hb k) (hlog k) (add_le_add_right (hb_le k) 1)
      _ = 1 - (1 + b k)⁻¹ := by field_simp [(hlog k).ne']; ring
      _ ≤ Real.log (1 + b k) := Real.one_sub_inv_le_log_of_pos (hlog k)
  have hu := hlogs.tsum_le_tsum
    (fun k => by simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (hlog k))
    hb_sum.summable
  have hb_div := hb_sum.div_const (1 + a)
  have hl := hb_div.summable.tsum_le_tsum hlower hlogs
  rw [hb_sum.tsum_eq] at hu
  rw [hb_div.tsum_eq] at hl
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg hu), Real.exp_le_exp.mpr (neg_le_neg hl)⟩

private theorem exp_neg_sub_exp_neg_le {x y : ℝ} :
    Real.exp (-y) - Real.exp (-x) ≤ (x - y) * Real.exp (-y) := by
  have he := Real.one_sub_le_exp_neg (x - y)
  calc
    Real.exp (-y) - Real.exp (-x) =
        (1 - Real.exp (-(x - y))) * Real.exp (-y) := by
          rw [sub_mul, one_mul, ← Real.exp_add]
          congr 2
          ring
    _ ≤ (x - y) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le

private theorem reciprocal_product_scaled_bounds (ε : PositiveTime) {x : ℝ} (hx : 0 ≤ x) :
    let v := ((qPochhammerInf (qWhittakerQ ε) (-(↑(ε.1 * x) : ℂ)))⁻¹).re
    v ∈ Icc (0 : ℝ) 1 ∧ |v - Real.exp (-x)| ≤ 16 * ε.1 := by
  let e : ℝ := ε.1
  have he : 0 < e := ε.2
  have hexp : 0 < Real.exp (-e) := Real.exp_pos _
  have hd : 0 < 1 - Real.exp (-e) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  -- The geometric factor is between one and one plus the mesh.
  have hratio₁ : 1 ≤ e / (1 - Real.exp (-e)) := by
    apply (le_div_iff₀ hd).mpr
    linarith [Real.one_sub_le_exp_neg e]
  have hratio₂ : e / (1 - Real.exp (-e)) ≤ 1 + e := by
    apply (div_le_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp e) hexp.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    nlinarith only [h]
  have hd₁ : 0 < 1 + e * x := by positivity
  let y := x / (1 + e * x)
  have hy : 0 ≤ y := div_nonneg hx hd₁.le
  have hxy : y ≤ x := div_le_self hx (by linarith [mul_nonneg he.le hx])
  have hbound := qPochhammerInf_neg_real_inv_bounds (qWhittakerQ ε) (mul_nonneg he.le hx)
  dsimp only [qWhittakerQ] at hbound
  let v := ((qPochhammerInf (qWhittakerQ ε) (-(↑(e * x) : ℂ)))⁻¹).re
  change Real.exp (-(e * x / (1 - Real.exp (-e)))) ≤ v ∧
    v ≤ Real.exp (-(e * x / (1 - Real.exp (-e)) / (1 + e * x))) at hbound
  have hv₁ : Real.exp (-((1 + e) * x)) ≤ v := by
    refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans hbound.1
    rw [mul_comm e x, mul_div_assoc, mul_comm (1 + e) x]
    exact mul_le_mul_of_nonneg_left hratio₂ hx
  have hv₂ : v ≤ Real.exp (-y) := by
    refine hbound.2.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    apply div_le_div_of_nonneg_right _ hd₁.le
    rw [mul_comm e x, mul_div_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio₁ hx
  refine ⟨⟨(Real.exp_pos _).le.trans hv₁,
    hv₂.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · -- The lower exponential differs from the target by at most the mesh.
    have hgap := exp_neg_sub_exp_neg_le (x := (1 + e) * x) (y := x)
    have hsmall : x * Real.exp (-x) ≤ 1 := by
      calc
        x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hsmall he.le
    nlinarith only [hgap, hv₁, hmul, he]
  · -- On e*x ≤ 1 the loss of exponent is at most e*x^2, with y ≥ x/2.
    by_cases hsmall : e * x ≤ 1
    · have hy_half : x / 2 ≤ y := by
        apply div_le_div_of_nonneg_left hx hd₁
        linarith
      have hydiff : x - y ≤ e * x ^ 2 := by
        have hyd : y * (1 + e * x) = x := div_mul_cancel₀ x hd₁.ne'
        nlinarith only [hyd, mul_le_mul_of_nonneg_right hxy (mul_nonneg he.le hx)]
      have hexp_half : Real.exp (-y) ≤ Real.exp (-(x / 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg hy_half)
      have hsq : x ^ 2 ≤ 16 * Real.exp (x / 2) := by
        have h := (show x / 4 ≤ Real.exp (x / 4) by linarith [Real.add_one_le_exp (x / 4)])
        have hpow := pow_le_pow_left₀ (show 0 ≤ x / 4 by positivity) h 2
        rw [pow_two (Real.exp _), ← Real.exp_add, show x / 4 + x / 4 = x / 2 by ring] at hpow
        nlinarith only [hpow]
      calc
        v - Real.exp (-x) ≤ Real.exp (-y) - Real.exp (-x) := sub_le_sub_right hv₂ _
        _ ≤ (x - y) * Real.exp (-y) := exp_neg_sub_exp_neg_le
        _ ≤ (e * x ^ 2) * Real.exp (-(x / 2)) :=
          mul_le_mul hydiff hexp_half (Real.exp_pos _).le (by positivity)
        _ ≤ (e * (16 * Real.exp (x / 2))) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq he.le) (Real.exp_pos _).le
        _ = 16 * e := by
          rw [← mul_assoc e 16 _, mul_assoc (e * 16), ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, mul_one, mul_comm]
    · -- On e*x > 1 the upper exponential is itself at most twice the mesh.
      have hy_big : (2 * e)⁻¹ ≤ y := by
        rw [← one_div]
        apply (div_le_div_iff₀ (by positivity : 0 < 2 * e) hd₁).mpr
        nlinarith only [lt_of_not_ge hsmall]
      have hsmall_exp : Real.exp (-y) ≤ 2 * e := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity : 0 < 2 * e)]
        linarith [Real.add_one_le_exp y]
      linarith [hv₂, (Real.exp_pos (-x)).le]

private theorem qWhittakerZeta_mul_last (N : ℕ) (τ ε u : PositiveTime) (lam : QPartition N) :
    qWhittakerZeta N τ ε u * (qWhittakerQ ε).1 ^ lam.1 (Fin.last N) =
      -(ε.1 * (u.1 * Real.exp (-qWhittakerRescale N τ ε lam (Fin.last N)))) := by
  let e : ℝ := ε.1
  let L : ℕ := lam.1 (Fin.last N)
  have he : e ≠ 0 := ε.2.ne'
  -- The last-coordinate logarithm supplies the inverse power e⁻ᴺ.
  have hcoeff : (N : ℝ) - 2 * (Fin.last N).val = -(N : ℝ) := by simp; ring
  have hexponent :
      -qWhittakerRescale N τ ε lam (Fin.last N) =
        τ.1 / e + (L : ℝ) * -e + (N : ℝ) * Real.log e := by
    change -(e * ((L : ℝ) - τ.1 / e ^ 2) + ((N : ℝ) - 2 * (Fin.last N).val) * Real.log e) = _
    rw [hcoeff]
    field_simp [he]
    ring
  rw [hexponent, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log ε.2]
  change -(e ^ (N + 1) * Real.exp (τ.1 / e) * u.1) * (Real.exp (-e)) ^ L =
    -(e * (u.1 * (Real.exp (τ.1 / e) * Real.exp (-e) ^ L * e ^ N)))
  rw [pow_succ e N]
  ring

/-- At the parameters in BCF `scalings`, the real q-Laplace test in
`Neilpolyproof`, Step 1, lies in `[0,1]`. Its error against the reflected
last-coordinate test is bounded uniformly over partitions by sixteen times the mesh. -/
theorem qLaplaceTest_scaled_bounds (N : ℕ) (τ ε u : PositiveTime) (lam : QPartition N) :
    let ζ : Iio (0 : ℝ) := ⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
      (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩
    qLaplaceTest N (qWhittakerQ ε) ζ lam ∈ Icc (0 : ℝ) 1 ∧
      |qLaplaceTest N (qWhittakerQ ε) ζ lam -
        Real.exp (-u.1 * Real.exp (-qWhittakerRescale N τ ε lam (Fin.last N)))|
      ≤ 16 * ε.1 := by
  dsimp only [qLaplaceTest]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, qWhittakerZeta_mul_last,
    Complex.ofReal_neg, neg_mul]
  exact reciprocal_product_scaled_bounds ε (mul_nonneg u.2.le (Real.exp_pos _).le)

/-- The uniform estimate in BCF `Neilpolyproof`, Step 1, passes to
expectations under the normalized prelimit law of BCF `theorem26`.
Both tests are integrable under that law. -/
theorem qLaplaceTest_scaled_integral_bounds (N : ℕ) (τ ε u : PositiveTime)
    [IsProbabilityMeasure (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))] :
    let ζ : Iio (0 : ℝ) := ⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
      (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩
    let μ := qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)
    let f := fun lam => Real.exp (-u.1 * Real.exp (-qWhittakerRescale N τ ε lam (Fin.last N)))
    Integrable (qLaplaceTest N (qWhittakerQ ε) ζ) μ ∧ Integrable f μ ∧
      |(∫ lam, qLaplaceTest N (qWhittakerQ ε) ζ lam ∂μ) - (∫ lam, f lam ∂μ)| ≤ 16 * ε.1 := by
  dsimp only
  let ζ : Iio (0 : ℝ) := ⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
    (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩
  let μ := qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)
  let g := qLaplaceTest N (qWhittakerQ ε) ζ
  let f := fun lam => Real.exp (-u.1 * Real.exp (-qWhittakerRescale N τ ε lam (Fin.last N)))
  -- The partition carrier is countable and both tests take values in the unit interval.
  have hg : Integrable g μ := by
    refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
      (ae_of_all _ fun lam => ?_)
    have h := (qLaplaceTest_scaled_bounds N τ ε u lam).1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hf : Integrable f μ := by
    refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (ae_of_all _ fun lam => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr u.2.le) (Real.exp_pos _).le)
  refine ⟨hg, hf, ?_⟩
  -- Integrating the uniform bound retains the same error since the law has mass one.
  rw [← integral_sub hg hf, ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun lam => g lam - f lam)
      (ae_of_all _ fun lam => by
        rw [Real.norm_eq_abs]
        exact (qLaplaceTest_scaled_bounds N τ ε u lam).2)

/-- Borodin–Corwin `decaynueqn` bounds the magnitude of the normalized
Plancherel exponential by a Gaussian over the full rescaled torus. -/
theorem norm_qPlancherel_exponential_le (N : ℕ) (τ ε : PositiveTime) (ν : TodaState N)
    (hν : ∀ j, |ε.1 * ν j| ≤ Real.pi) :
    let γ := (qWhittakerGamma τ ε).1
    let z := fun j => Complex.exp (Complex.I * ((ε.1 * ν j : ℝ) : ℂ))
    ‖Complex.exp ((γ : ℂ) * ∑ j, z j) /
        Complex.exp ((γ * (N + 1) : ℝ) + Complex.I * ((τ.1 / ε.1 * ∑ j, ν j : ℝ) : ℂ))‖ ≤
      Real.exp (-(τ.1 / 6) * ∑ j, (ν j) ^ 2) := by
  let γ := (qWhittakerGamma τ ε).1
  let z := fun j => Complex.exp (Complex.I * ((ε.1 * ν j : ℝ) : ℂ))
  have hz (j : Fin (N + 1)) : (z j).re = Real.cos (ε.1 * ν j) := by
    simp [z, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hcoef : (1 : ℝ) / 6 ≤ 2 / Real.pi ^ 2 := by
    refine (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr ?_
    have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    nlinarith only [hπ]
  -- The imaginary phase has no effect on the norm. Each cosine supplies a quadratic loss.
  have hpoint (j : Fin (N + 1)) : Real.cos (ε.1 * ν j) - 1 ≤
      -(ε.1 ^ 2 / 6) * (ν j) ^ 2 := by
    have h := Real.cos_le_one_sub_mul_cos_sq (hν j)
    have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (ε.1 * ν j))
    convert (show Real.cos (ε.1 * ν j) - 1 ≤ -((1 : ℝ) / 6 * (ε.1 * ν j) ^ 2) by
      linarith only [h, hm]) using 1
    ring
  have hsum : (∑ j, Real.cos (ε.1 * ν j)) - (N + 1 : ℝ) ≤
      -(ε.1 ^ 2 / 6) * ∑ j, (ν j) ^ 2 := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
  change ‖Complex.exp ((γ : ℂ) * ∑ j, z j) /
    Complex.exp ((γ * (N + 1) : ℝ) + Complex.I * ((τ.1 / ε.1 * ∑ j, ν j : ℝ) : ℂ))‖ ≤ _
  simp only [norm_div, Complex.norm_exp, ← Real.exp_sub, Real.exp_le_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, Complex.re_sum, hz]
  rw [← mul_sub]
  have hscale : γ * (-(ε.1 ^ 2 / 6)) = -(τ.1 / 6) := by
    dsimp only [γ, qWhittakerGamma]
    field_simp [ε.2.ne']
  rw [← hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (qWhittakerGamma τ ε).2.le

private theorem tendsto_plancherel_exponent_coordinate (τ : PositiveTime) (a : ℝ) :
    Tendsto (fun ε : PositiveTime => ((τ.1 / ε.1 ^ 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((ε.1 * a : ℝ) : ℂ)) - 1 -
        Complex.I * ((ε.1 * a : ℝ) : ℂ)))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 ((-(τ.1 * a ^ 2) / 2 : ℝ) : ℂ)) := by
  by_cases ha : a = 0
  · simp [ha]
  let l := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  let v := fun ε : PositiveTime => Complex.I * ((ε.1 * a : ℝ) : ℂ)
  let R := fun w : ℂ => Complex.exp w - (1 + w + w ^ 2 / 2)
  have hε : Tendsto (Subtype.val : PositiveTime → ℝ) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hv : Tendsto v l (𝓝 0) := by
    have h : Tendsto (fun ε : PositiveTime => ε.1 * a) l (𝓝 0) := by
      simpa only [zero_mul] using hε.mul_const a
    simpa only [v, Function.comp_apply, Complex.ofReal_zero, mul_zero] using
      ((Complex.continuous_ofReal.tendsto 0).comp h).const_mul Complex.I
  -- The constant and linear terms are removed by the Plancherel centering.
  have hR : Tendsto (fun w : ℂ => R w / w ^ 2) (𝓝 0) (𝓝 0) := by
    have hzero (w : ℂ) (hw : w ^ 2 = 0) : R w = 0 := by
      have hw₀ : w = 0 := not_imp_not.mp (fun h => pow_ne_zero 2 h) hw
      simp [R, hw₀]
    have hsum (w : ℂ) : (∑ j ∈ Finset.range 3, w ^ j / j.factorial) = 1 + w + w ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ]
    apply (Asymptotics.isLittleO_iff_tendsto hzero).mp
    simpa only [R, hsum] using Complex.exp_sub_sum_range_succ_isLittleO_pow 2
  have h := ((hR.comp hv).const_mul ((-(τ.1 * a ^ 2) : ℝ) : ℂ)).add_const
    ((-(τ.1 * a ^ 2) / 2 : ℝ) : ℂ)
  simp only [mul_zero, zero_add] at h
  refine h.congr fun ε => ?_
  change ((-(τ.1 * a ^ 2) : ℝ) : ℂ) * (R (v ε) / v ε ^ 2) +
    ((-(τ.1 * a ^ 2) / 2 : ℝ) : ℂ) =
      ((τ.1 / ε.1 ^ 2 : ℝ) : ℂ) * (Complex.exp (v ε) - 1 - v ε)
  have hve : v ε ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero ε.2.ne' ha))
  have hscale : ((τ.1 / ε.1 ^ 2 : ℝ) : ℂ) * v ε ^ 2 = ((-(τ.1 * a ^ 2) : ℝ) : ℂ) := by
    simp only [v, mul_pow, Complex.I_sq, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero.mpr ε.2.ne']
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← hscale]
  dsimp only [R]
  field_simp [hve]
  ring

/-- The centered Plancherel exponential in Borodin–Corwin `Qlemma`,
Step 2, converges to the Gaussian factor at each fixed spectral vector. -/
theorem tendsto_qPlancherel_exponential (N : ℕ) (τ : PositiveTime) (ν : TodaState N) :
    Tendsto (fun ε : PositiveTime =>
      let γ := τ.1 / ε.1 ^ 2
      let z := fun j => Complex.exp (Complex.I * ((ε.1 * ν j : ℝ) : ℂ))
      Complex.exp ((γ : ℂ) * ∑ j, z j) /
        Complex.exp ((γ * (N + 1) : ℝ) + Complex.I * ((τ.1 / ε.1 * ∑ j, ν j : ℝ) : ℂ)))
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((Real.exp (-(τ.1 * ∑ j, (ν j) ^ 2) / 2) : ℝ) : ℂ)) := by
  have h := (tendsto_finsetSum Finset.univ
    (fun j (_ : j ∈ Finset.univ) => tendsto_plancherel_exponent_coordinate τ (ν j))).cexp
  have hsum : (∑ j, (-(τ.1 * (ν j) ^ 2) / 2 : ℝ)) = -(τ.1 * ∑ j, (ν j) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [← Complex.ofReal_sum, hsum, ← Complex.ofReal_exp] at h
  refine h.congr fun ε => ?_
  dsimp only
  rw [← Complex.exp_sub]
  congr 1
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_sum]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ε.2.ne']
  ring

/-- The mesh normalization in Borodin–Corwin `qfactCor` and `meas`.
The first-order factor `1 - q` is asymptotic to the mesh. -/
theorem tendsto_qWhittaker_mesh_ratio :
    Tendsto (fun ε : PositiveTime => (1 - (qWhittakerQ ε).1) / ε.1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    simpa only [Pi.sub_def, neg_zero, Real.exp_zero, one_mul, sub_neg_eq_add, zero_add] using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_neg (0 : ℝ)).exp)
  have hs : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, add_zero, neg_zero, Real.exp_zero, sub_self, sub_zero,
      smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg] using hd.tendsto_slope_zero_right
  exact hs.comp tendsto_comap

/-- Borodin–Corwin `Qlemma`, Step 3 and equation `meas`: in coordinates
`zⱼ = exp(-i ενⱼ)`, the normalized torus weight converges pointwise to the
Sklyanin density. The imaginary powers of the mesh cancel over ordered pairs. -/
theorem tendsto_qTorus_sklyaninDensity (N : ℕ) (ν : TodaState N) :
    Tendsto (fun ε : PositiveTime =>
      let q := qWhittakerQ ε
      ((((2 * Real.pi : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
        qPochhammerInf q (Complex.exp (-(ε.1 : ℂ) * (Complex.I * ((ν j - ν k : ℝ) : ℂ)))) /
          ((ε.1 : ℂ) * qPochhammerInf q (q.1 : ℂ))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (sklyaninDensity N ν)) := by
  let l : Filter PositiveTime := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hl : NeBot l := by
    dsimp only [l]
    rw [Filter.comap_neBot_iff_frequently]
    exact (eventually_mem_nhdsWithin.frequently).mono fun t ht => ⟨⟨t, ht⟩, rfl⟩
  let z := fun j k => Complex.I * ((ν j - ν k : ℝ) : ℂ)
  let δ := fun ε : PositiveTime => (1 : ℂ) - ((qWhittakerQ ε).1 : ℂ)
  let r := fun ε : PositiveTime => δ ε / (ε.1 : ℂ)
  have hr : Tendsto r l (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp tendsto_qWhittaker_mesh_ratio
    change Tendsto (fun ε : PositiveTime => (((1 - (qWhittakerQ ε).1) / ε.1 : ℝ) : ℂ))
      l (𝓝 ((1 : ℝ) : ℂ)) at h
    simpa only [r, δ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one] using h
  -- Apply the reciprocal Gamma limit at each fixed spectral difference.
  have hΓ (j k) : Tendsto (fun ε : PositiveTime => r ε * bcfReciprocalQGamma ε (z j k))
      l (𝓝 (Complex.Gamma (z j k))⁻¹) := by
    have h := bcf_q_reciprocal_gamma_tendsto (e := id) (z := fun _ => z j k)
      (l := l) tendsto_comap tendsto_const_nhds
    simpa only [id_eq, one_mul] using hr.mul h
  unfold sklyaninDensity
  apply Tendsto.const_mul
  refine (tendsto_finsetProd Finset.univ
    (fun j _ => tendsto_finsetProd (Finset.univ.erase j) (fun k _ => hΓ j k))).congr ?_
  intro ε
  have hδ : δ ε ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (qWhittakerQ ε).2.2.ne')
  -- The ordered differences sum to zero, with or without diagonal terms.
  have hsum : ∑ j, ∑ k ∈ Finset.univ.erase j, z j k = 0 := by
    have hrow (j : Fin (N + 1)) : ∑ k ∈ Finset.univ.erase j, z j k = ∑ k, z j k := by
      simpa only [show z j j = 0 by simp [z], zero_add] using
        (Finset.add_sum_erase Finset.univ (z j) (Finset.mem_univ j))
    rw [Finset.sum_congr rfl (fun j _ => hrow j)]
    simp only [z, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_nsmul, sub_self]
  have hphase : (∏ j, ∏ k ∈ Finset.univ.erase j,
      Complex.exp (Complex.log (δ ε) * z j k)) = 1 := by
    simp_rw [← Complex.exp_sum, ← Finset.mul_sum, hsum, mul_zero, Complex.exp_zero]
  have hfactor (j k) : r ε * bcfReciprocalQGamma ε (z j k) =
      (qPochhammerInf (qWhittakerQ ε) (Complex.exp (-(ε.1 : ℂ) * z j k)) /
        ((ε.1 : ℂ) * qPochhammerInf (qWhittakerQ ε) ((qWhittakerQ ε).1 : ℂ))) *
          Complex.exp (Complex.log (δ ε) * z j k) := by
    unfold bcfReciprocalQGamma r
    dsimp only
    change δ ε / (ε.1 : ℂ) * (_ * δ ε ^ (z j k - 1)) = _
    rw [Complex.cpow_sub _ _ hδ, Complex.cpow_one, Complex.cpow_def_of_ne_zero hδ]
    have hden : qPochhammerInf (qWhittakerQ ε) ((qWhittakerQ ε).1 : ℂ) ≠ 0 :=
      PathLaws.Macdonald.qPochhammerInf_ne_zero _ (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (qWhittakerQ ε).2.1]
          using (qWhittakerQ ε).2.2)
    field_simp [hδ, Complex.ofReal_ne_zero.mpr ε.2.ne', hden]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  rw [hphase, mul_one]

end
end KPZErgodicity.GridTail
