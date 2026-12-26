module

public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import PathLaws.Polymer.OCY.OcyFredholmAsymptotics

@[expose] public section

/-! # Exact finite-rank saddle and its physical scale -/

namespace KPZErgodicity.GridTail

open Filter Set PathLaws.Polymer.OCY
open scoped Topology

local notation "κ₀" => (fun x : ℝ => Complex.re (deriv Complex.digamma x))

local notation "ψ" => (fun x : ℝ => Complex.re (Complex.digamma x))

private theorem inverse_power_sum_bounds (x : ℝ) (p : ℕ) (hx : 0 < x) (hp : 1 < p) :
    Summable (fun n : ℕ => (x + n)⁻¹ ^ p) ∧
    (∑' n : ℕ, (x + n)⁻¹ ^ p) ≤ x ^ (1 - (p : ℝ)) / ((p : ℝ) - 1) + x⁻¹ ^ p := by
  have h := bcf_phase_inverse_power_sum_bounds x (p : ℝ) hx (by exact_mod_cast hp)
  have he (y : ℝ) (hy : 0 < y) : y ^ (-(p : ℝ)) = y⁻¹ ^ p := by
    rw [Real.rpow_neg hy.le, Real.rpow_natCast, inv_pow]
  simp_rw [he x hx] at h
  have hh (n : ℕ) : (x + (n : ℝ)) ^ (-(p : ℝ)) = (x + n)⁻¹ ^ p :=
    he _ (by positivity)
  simp_rw [hh] at h
  exact ⟨h.1, h.2.2⟩

private theorem trigamma_eq_tsum (x : ℝ) (hx : 0 < x) :
    κ₀ x = ∑' n : ℕ, (x + n)⁻¹ ^ 2 := by
  have he (n : ℕ) :
      (((x : ℂ) + n) ^ 2)⁻¹ = (((x + (n : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [inv_pow]
  change (deriv Complex.digamma (x : ℂ)).re = _
  rw [(bcf_digamma_derivatives (z := x) (by simpa only [Complex.ofReal_re])).1.deriv]
  simp_rw [he, ← Complex.ofReal_tsum (fun n : ℕ => (x + n)⁻¹ ^ 2), Complex.ofReal_re]

private theorem trigamma_remainder (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ x⁻¹ + x⁻¹ ^ 2 / 2 + x⁻¹ ^ 3 / 6 - κ₀ x ∧
    x⁻¹ + x⁻¹ ^ 2 / 2 + x⁻¹ ^ 3 / 6 - κ₀ x ≤ x⁻¹ ^ 5 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let A (y : ℝ) := y⁻¹ + y⁻¹ ^ 2 / 2 + y⁻¹ ^ 3 / 6
  let r (n : ℕ) := (6 * (x + n) ^ 3 * (x + (n + 1 : ℕ)) ^ 3 : ℝ)⁻¹
  -- Subtract the first three asymptotic terms by telescoping over unit shifts.
  have hstep (n : ℕ) :
      A (x + n) - A (x + (n + 1 : ℕ)) - (x + n)⁻¹ ^ 2 = r n := by
    have hy : 0 < x + (n : ℝ) := by positivity
    have hy' : 0 < x + (n : ℝ) + 1 := by positivity
    dsimp only [A, r]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    field_simp
    ring
  have hr₀ (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hr₆ (n : ℕ) : r n ≤ (x + n)⁻¹ ^ 6 / 6 := by
    rw [show (x + (n : ℝ))⁻¹ ^ 6 / 6 = (6 * (x + n) ^ 6)⁻¹ by field]
    dsimp only [r]
    apply inv_anti₀ (by positivity)
    rw [show (6 : ℝ) * (x + n) ^ 6 = 6 * (x + n) ^ 3 * (x + n) ^ 3 by ring]
    gcongr
    exact_mod_cast Nat.le_succ n
  obtain ⟨hs₆, hb₆⟩ := inverse_power_sum_bounds x 6 hx₀ (by decide)
  have hs := (inverse_power_sum_bounds x 2 hx₀ (by decide)).1
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r n) atTop (𝓝 (A x - κ₀ x)) := by
    have hi : Tendsto (fun n : ℕ => (x + n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
    have hA : Tendsto (fun n : ℕ => A (x + n)) atTop (𝓝 0) := by
      simpa only [A, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div,
        add_zero] using (hi.add ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 6)
    have hh := (tendsto_const_nhds (x := A x) |>.sub hA).sub hs.hasSum.tendsto_sum_nat
    rw [← trigamma_eq_tsum x hx₀, sub_zero] at hh
    apply hh.congr'
    filter_upwards with N
    simp only [← hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub' (fun n : ℕ => A (x + n)),
      Nat.cast_zero, add_zero]
  have hbound : (∑' n : ℕ, (x + n)⁻¹ ^ 6 / 6) ≤ x⁻¹ ^ 5 := by
    rw [tsum_div_const]
    norm_num only [Nat.cast_ofNat] at hb₆
    rw [
      Real.rpow_neg hx₀.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast,
      ← inv_pow] at hb₆
    have hi : x⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hx
    have hp : x⁻¹ ^ 6 ≤ x⁻¹ ^ 5 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hi
    linarith only [hb₆, hp, show 0 ≤ x⁻¹ ^ 5 by positivity]
  refine ⟨ge_of_tendsto hsum (.of_forall fun N => Finset.sum_nonneg fun n _ => hr₀ n),
    le_of_tendsto hsum (.of_forall fun N => ?_)⟩
  calc
    _ ≤ ∑ n ∈ Finset.range N, (x + n)⁻¹ ^ 6 / 6 := Finset.sum_le_sum fun n _ => hr₆ n
    _ ≤ ∑' n : ℕ, (x + n)⁻¹ ^ 6 / 6 :=
      (hs₆.div_const 6).sum_le_tsum _ fun _ _ => by positivity
    _ ≤ _ := hbound

private theorem digamma_remainder (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ ψ x - Real.log x + x⁻¹ / 2 + x⁻¹ ^ 2 / 12 ∧
    ψ x - Real.log x + x⁻¹ / 2 + x⁻¹ ^ 2 / 12 ≤ x⁻¹ ^ 4 := by
  let R (y : ℝ) := ψ y - Real.log y + y⁻¹ / 2 + y⁻¹ ^ 2 / 12
  let U (y : ℝ) := R y - y⁻¹ ^ 4
  have hR (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) :
      HasDerivAt R (κ₀ y - (y⁻¹ + y⁻¹ ^ 2 / 2 + y⁻¹ ^ 3 / 6)) y := by
    have hy₀ : 0 < y := zero_lt_one.trans_le hy
    have hd := (bcf_digamma_derivatives (z := y) (by simpa only [Complex.ofReal_re])).1
    have hψ := hd.real_of_complex
    rw [← hd.deriv] at hψ
    have hi := (hasDerivAt_id y).inv hy₀.ne'
    convert ((hψ.fun_sub (Real.hasDerivAt_log hy₀.ne')).fun_add (hi.div_const 2)).fun_add
      ((hi.fun_pow 2).div_const 12) using 1
    · rfl
    · simp only [id_eq, Pi.inv_apply, neg_div, one_div, ← inv_pow]
      ring
  have hU (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) :
      HasDerivAt U (κ₀ y - (y⁻¹ + y⁻¹ ^ 2 / 2 + y⁻¹ ^ 3 / 6) + 4 * y⁻¹ ^ 5) y := by
    have hy₀ : 0 < y := zero_lt_one.trans_le hy
    convert (hR y hy).fun_sub (((hasDerivAt_id y).inv hy₀.ne').fun_pow 4) using 1
    · rfl
    · simp only [id_eq, Pi.inv_apply, neg_div, one_div, ← inv_pow]
      ring
  -- Integrate the trigamma remainder bounds by monotonicity.
  have hanti : AntitoneOn R (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun y hy => (hR y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hR y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hR y (interior_subset hy)).deriv]
    exact sub_nonpos.mpr (sub_nonneg.mp (trigamma_remainder y (interior_subset hy)).1)
  have hmono : MonotoneOn U (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y hy => (hU y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hU y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [(hU y (interior_subset hy)).deriv]
    linarith only [(trigamma_remainder y (interior_subset hy)).2, show 0 ≤ y⁻¹ ^ 5 by
      have : 1 ≤ y := interior_subset hy
      positivity]
  -- At the positive integers the constant term is fixed by the harmonic limit.
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hp : Tendsto (fun n : ℕ => ψ ((n : ℝ) + 1) - Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hh := Real.tendsto_harmonic_sub_log_add_one.sub_const Real.eulerMascheroniConstant
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards with n
    rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.digamma_nat_add_one,
      Complex.sub_re, Complex.ofReal_re]
    simp only [← Complex.ofReal_ratCast, Complex.ofReal_re]
    ring
  have hlim : Tendsto (fun n : ℕ => R ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [R, add_zero, zero_div, zero_pow (by decide : 2 ≠ 0)] using
      (hp.add (hi.div_const 2)).add ((hi.pow 2).div_const 12)
  have hlim' : Tendsto (fun n : ℕ => U ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [U, sub_zero, zero_pow (by decide : 4 ≠ 0)] using hlim.sub (hi.pow 4)
  have he := tendsto_atTop.1 hn x
  refine ⟨le_of_tendsto hlim (he.mono fun _ h => hanti hx (hx.trans h) h), ?_⟩
  exact sub_nonpos.mp (ge_of_tendsto hlim' (he.mono fun _ h => hmono hx (hx.trans h) h))


/-- BCF `PFeqKappa`. The integral comparison for the trigamma series bounds it
between the inverse saddle and that inverse plus its square. -/
private theorem bcf_trigamma_bounds (x : ℝ) (hx : 0 < x) :
    x⁻¹ ≤ (deriv Complex.digamma x).re ∧
    (deriv Complex.digamma x).re ≤ x⁻¹ + x⁻¹ ^ 2 := by
  rw [show (deriv Complex.digamma (x : ℂ)).re = _ from trigamma_eq_tsum x hx]
  obtain ⟨_, hlo, hhi⟩ := bcf_phase_inverse_power_sum_bounds x 2 hx (by norm_num)
  have hone : x ^ (1 - (2 : ℝ)) / (2 - 1) = x⁻¹ := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg hx.le, Real.rpow_one]
    norm_num
  have htwo (n : ℕ) : (x + (n : ℝ)) ^ (-(2 : ℝ)) = (x + n)⁻¹ ^ 2 := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, inv_pow]
  have hz := htwo 0
  rw [Nat.cast_zero, add_zero] at hz
  simpa only [hone, htwo, hz] using And.intro hlo hhi

private theorem log_one_add_cubic (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    |Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3)| ≤ a ^ 4 := by
  have hnorm : ‖(a : ℂ)‖ = a := Complex.norm_of_nonneg ha
  have hv := Complex.norm_log_sub_logTaylor_le 3 (z := (a : ℂ)) (by rw [hnorm]; linarith)
  have hpoly : Complex.logTaylor 4 (a : ℂ) = ((a - a ^ 2 / 2 + a ^ 3 / 3 : ℝ) : ℂ) := by
    push_cast
    norm_num [Complex.logTaylor, Finset.sum_range_succ]
    ring
  have hpos : 0 ≤ 1 + a := by positivity
  rw [hnorm, hpoly, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hpos,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hv
  have hi : (1 - a)⁻¹ ≤ 2 := by
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ a ^ 4 * (1 - a)⁻¹ / 4 := by norm_num at hv ⊢; exact hv
    _ ≤ a ^ 4 * 2 / 4 := by gcongr
    _ ≤ a ^ 4 := by linarith only [show 0 ≤ a ^ 4 by positivity]

/-- BCF `proofCDRP`: the approved derivation replaces its higher-order inverse
expansion with the exact saddle equation, leading scale, and cancellation directly
in the saddle variable. The digamma and trigamma expansions through cubic order
give the inverse-fourth-power error per layer. `log_bcf_argument_error` applies
this bound using d = mκ² and the d/24 correction. -/
private theorem bcf_saddle_normalization_bound (x : ℝ) (hx : 2 ≤ x) :
    let k := (deriv Complex.digamma x).re
    |k ^ 2 / 24 + (x * k - 1) - Real.log (x * k) -
      ((Complex.digamma x).re - Real.log x) - k / 2| ≤ 6 * x⁻¹ ^ 4 := by
  let k := (deriv Complex.digamma (x : ℂ)).re
  let t := x⁻¹
  let a := x * k - 1
  let b := t / 2 + t ^ 2 / 6
  let c := t + t ^ 2 / 2 + t ^ 3 / 6
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hx
  have hxt : x * t = 1 := mul_inv_cancel₀ hx₀.ne'
  have htpow (n : ℕ) : t ^ (n + 1) ≤ t ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  obtain ⟨hklo, hkhi⟩ := bcf_trigamma_bounds x hx₀
  obtain ⟨hc₀, hc₅⟩ := trigamma_remainder x hx₁
  change 0 ≤ c - k at hc₀
  change c - k ≤ t ^ 5 at hc₅
  have hxc : x * c - 1 = b := by
    dsimp only [c, b]
    calc
      _ = x * t * (1 + t / 2 + t ^ 2 / 6) - 1 := by ring
      _ = _ := by rw [hxt]; ring
  have ha₀ : 0 ≤ a := by
    have h := mul_le_mul_of_nonneg_left hklo hx₀.le
    change x * t ≤ x * k at h
    rw [hxt] at h
    exact sub_nonneg.mpr h
  have hat : a ≤ t := by
    have h := mul_le_mul_of_nonneg_left hkhi hx₀.le
    change x * k ≤ x * (t + t ^ 2) at h
    rw [show x * (t + t ^ 2) = x * t * (1 + t) by ring, hxt, one_mul] at h
    exact sub_le_iff_le_add.mpr (by linarith only [h])
  have hba : b - a = x * (c - k) := by rw [← hxc]; dsimp only [a]; ring
  have hab : |a - b| ≤ t ^ 4 := by
    rw [abs_sub_comm, hba, abs_of_nonneg (mul_nonneg hx₀.le hc₀)]
    calc
      _ ≤ x * t ^ 5 := mul_le_mul_of_nonneg_left hc₅ hx₀.le
      _ = t ^ 4 := by rw [pow_succ, ← mul_assoc, mul_comm x (t ^ 4), mul_assoc, hxt, mul_one]
  have hkc : |k - c| ≤ t ^ 4 := by
    rw [abs_sub_comm, abs_of_nonneg hc₀]
    exact hc₅.trans (htpow 4)
  have ht₂ : t ^ 2 ≤ t := by simpa only [Nat.reduceAdd, pow_one] using htpow 1
  have ht₃ : t ^ 3 ≤ t ^ 2 := htpow 2
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := by dsimp only [b]; linarith only [ht', ht₂]
  have hc₁ : c ≤ 1 := by dsimp only [c]; linarith only [ht', ht₂, ht₃]
  have hk₀ : 0 ≤ k := ht.trans hklo
  have hk₁ : k ≤ 1 := (sub_nonneg.mp hc₀).trans hc₁
  have hlog := log_one_add_cubic a ha₀ (hat.trans ht')
  have hψ := (digamma_remainder x hx₁)
  let P (u v : ℝ) := u ^ 2 / 2 - u ^ 3 / 3 + v ^ 2 / 24 - v / 2 + t / 2 + t ^ 2 / 12
  -- The two asymptotic polynomials cancel to order three in the exact normalization.
  have hP₀ : P b c = -(t ^ 4 / 288 + t ^ 5 / 144 + t ^ 6 / 2592) := by
    dsimp only [P, b, c]
    ring
  have hP : |P b c| ≤ t ^ 4 := by
    have ht₅ : t ^ 5 ≤ t ^ 4 := htpow 4
    have ht₆ : t ^ 6 ≤ t ^ 5 := htpow 5
    rw [hP₀, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [ht₅, ht₆, show 0 ≤ t ^ 4 by positivity]
  have hfactor₁ : |(a + b) / 2 - (a ^ 2 + a * b + b ^ 2) / 3| ≤ 1 := by
    have ha₁ : a ≤ 1 := by linarith only [hat, ht']
    have h := mul_le_mul ha₁ hb₁ hb₀ zero_le_one
    have haa := mul_le_mul ha₁ ha₁ ha₀ zero_le_one
    have hbb := mul_le_mul hb₁ hb₁ hb₀ zero_le_one
    rw [abs_le]
    constructor <;> nlinarith only [ha₀, ha₁, hb₀, hb₁, h, haa, hbb]
  have hfactor₂ : |(k + c) / 24 - 1 / 2| ≤ 1 := by
    have hcpos : 0 ≤ c := by dsimp only [c]; positivity
    rw [abs_le]
    constructor <;> linarith only [hk₀, hk₁, hcpos, hc₁]
  have hdiff : |P a k - P b c| ≤ 2 * t ^ 4 := by
    rw [show P a k - P b c =
      (a - b) * ((a + b) / 2 - (a ^ 2 + a * b + b ^ 2) / 3) +
      (k - c) * ((k + c) / 24 - 1 / 2) by dsimp only [P]; ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ t ^ 4 * 1 + t ^ 4 * 1 := by rw [abs_mul, abs_mul]; gcongr
      _ = _ := by ring
  have hPa : |P a k| ≤ 3 * t ^ 4 := by
    calc
      _ = |P a k - P b c + P b c| := by rw [sub_add_cancel]
      _ ≤ |P a k - P b c| + |P b c| := abs_add_le _ _
      _ ≤ _ := by linarith only [hdiff, hP]
  have heq : k ^ 2 / 24 + (x * k - 1) - Real.log (x * k) - (ψ x - Real.log x) - k / 2 =
      P a k - (Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3)) -
      (ψ x - Real.log x + t / 2 + t ^ 2 / 12) := by
    rw [show 1 + a = x * k by dsimp only [a]; ring]
    dsimp only [P, a]
    ring
  change |k ^ 2 / 24 + (x * k - 1) - Real.log (x * k) - (ψ x - Real.log x) - k / 2| ≤ _
  rw [heq]
  calc
    _ ≤ |P a k - (Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3))| +
        |ψ x - Real.log x + t / 2 + t ^ 2 / 12| := by simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (G := ℝ) _ 0 _)
    _ ≤ |P a k| + |Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3)| + t ^ 4 := by
      rw [abs_of_nonneg hψ.1]
      exact add_le_add (by simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (G := ℝ) _ 0 _)) hψ.2
    _ ≤ _ := by
      have hl : a ^ 4 ≤ t ^ 4 := by gcongr
      linarith only [hPa, hlog, hl, show 0 ≤ t ^ 4 by positivity]

private theorem exists_trigamma_eq {k : ℝ} (hk : 0 < k) (hk' : k ≤ κ₀ 2) :
    ∃ x : ℝ, 2 ≤ x ∧ κ₀ x = k := by
  let b := max 2 (2 / k)
  have hb : 2 ≤ b := le_max_left _ _
  have hc : ContinuousOn κ₀ (Icc 2 b) := by
    intro x hx
    have hx₀ : 0 < x := zero_lt_two.trans_le hx.1
    exact (bcf_digamma_derivatives (z := x) (by simpa only [Complex.ofReal_re])).2.1.real_of_complex.continuousAt.continuousWithinAt
  have hb₀ : 0 < b := zero_lt_two.trans_le hb
  have hi : b⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_two.trans hb)
  have hupper : κ₀ b ≤ k := by
    calc
      _ ≤ b⁻¹ + b⁻¹ ^ 2 := (bcf_trigamma_bounds b hb₀).2
      _ ≤ 2 / b := by
        have hh := mul_le_of_le_one_right (inv_nonneg.mpr hb₀.le) hi
        rw [div_eq_mul_inv, pow_two]
        linarith only [hh]
      _ ≤ k := by
        apply (div_le_iff₀ hb₀).mpr
        have h := (div_le_iff₀ hk).mp (le_max_right 2 (2 / k))
        rwa [mul_comm] at h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hb hc ⟨hupper, hk'⟩
  exact ⟨x, hx.1, he⟩

private theorem log_bcf_argument_error (d S : PositiveTime) (N : ℕ) (x : ℝ)
    (hx : 2 ≤ x) (hsaddle : (bcfTime d N).1 = ((N : ℝ) + 1) * κ₀ x) :
    |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) *
      (x * κ₀ x - (Complex.digamma x).re) - Real.log S.1| ≤ 6 * d.1 / x ^ 2 := by
  let m : ℝ := (N : ℝ) + 1
  let k := κ₀ x
  let τ := (bcfTime d N).1
  have hm : 0 < m := by dsimp only [m]; positivity
  have hx₀ : 0 < x := zero_lt_two.trans_le hx
  have hk : 0 < k := (inv_pos.mpr hx₀).trans_le (bcf_trigamma_bounds x hx₀).1
  have hτ : τ = m * k := hsaddle
  have hτsq : τ ^ 2 = d.1 * m := Real.sq_sqrt (mul_nonneg d.2.le hm.le)
  have hd : d.1 = m * k ^ 2 := by
    rw [hτ, mul_pow] at hτsq
    apply mul_right_cancel₀ hm.ne'
    calc
      d.1 * m = m ^ 2 * k ^ 2 := hτsq.symm
      _ = _ := by ring
  have hτm : τ / m = k := by rw [hτ, mul_comm m k, mul_div_cancel_right₀ _ hm.ne']
  -- Expand the exact finite argument, including the correction d/24.
  -- The saddle equation gives d = mκ², so the correction is also per layer.
  have harg : Real.log (bcfArgument d S N).1 =
      Real.log S.1 + d.1 / 24 - (m + τ / 2 + m * Real.log k) := by
    change Real.log (S.1 * Real.exp (d.1 / 24) /
      (Real.exp (m + τ / 2) * (τ / m) ^ (N + 1))) = _
    rw [hτm, Real.log_div (mul_ne_zero S.2.ne' (Real.exp_pos _).ne') (by positivity),
      Real.log_mul S.2.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hk _).ne', Real.log_exp, Real.log_pow]
    simp only [Nat.cast_add, Nat.cast_one, m]
  have heq : Real.log (bcfArgument d S N).1 + m * (x * k - (Complex.digamma x).re) -
      Real.log S.1 = m * (k ^ 2 / 24 + (x * k - 1) - Real.log (x * k) -
        ((Complex.digamma x).re - Real.log x) - k / 2) := by
    rw [harg, hτ, hd, Real.log_mul hx₀.ne' hk.ne']
    ring
  have hsize : m / x ^ 2 ≤ d.1 := by
    have hsq : x⁻¹ ^ 2 ≤ k ^ 2 := by
      gcongr
      exact (bcf_trigamma_bounds x hx₀).1
    rw [hd, div_eq_mul_inv, ← inv_pow]
    gcongr
  change |Real.log (bcfArgument d S N).1 + m * (x * k - (Complex.digamma x).re) -
    Real.log S.1| ≤ _
  rw [heq, abs_mul, abs_of_pos hm]
  calc
    _ ≤ m * (6 * x⁻¹ ^ 4) := mul_le_mul_of_nonneg_left (bcf_saddle_normalization_bound x hx) hm.le
    _ = 6 * (m / x ^ 2) / x ^ 2 := by rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
    _ ≤ _ := by gcongr

/-- BCF `proofCDRP` with the exact finite `bcfTime` and `bcfArgument`.
The saddle choice has quantitative normalization error and the physical cubic scale. -/
theorem bcf_critical_point_scaling (d S : PositiveTime) :
    ∃ θ : ℕ → Ici (1 : ℝ),
      Tendsto (fun N => (θ N).1) atTop atTop ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1) ∧
      ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
        let x := (θ N).1
        let κ := (deriv Complex.digamma x).re
        let f := x * κ - (Complex.digamma x).re
        (bcfTime d N).1 = ((N : ℝ) + 1) * κ ∧
        |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2 := by
  let m (N : ℕ) : ℝ := (N : ℝ) + 1
  let k (N : ℕ) := (bcfTime d N).1 / m N
  have hm (N : ℕ) : 0 < m N := by dsimp only [m]; positivity
  have hk (N : ℕ) : 0 < k N := div_pos (bcfTime d N).2 (hm N)
  have hk_sq (N : ℕ) : k N ^ 2 = d.1 / m N := by
    dsimp only [k]
    rw [div_pow]
    change (Real.sqrt (d.1 * m N)) ^ 2 / m N ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg d.2.le (hm N).le)]
    field_simp
  have hm_top : Tendsto m atTop atTop := by
    simpa only [m, add_comm] using
      tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hk₀ : Tendsto k atTop (𝓝 0) := by
    have hd : Tendsto (fun N => d.1 / m N) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp hm_top).const_mul d.1
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hd
    rw [Real.sqrt_zero] at hs
    refine hs.congr' (.of_forall fun N => ?_)
    change Real.sqrt (d.1 / m N) = k N
    rw [← hk_sq, Real.sqrt_sq (hk N).le]
  -- Invert the trigamma saddle equation on the eventual positive range.
  have hsmall : ∀ᶠ N in atTop, k N ≤ κ₀ 2 := by
    have h2 : 0 < κ₀ 2 := (by norm_num : 0 < (2 : ℝ)⁻¹).trans_le (bcf_trigamma_bounds 2 (by norm_num)).1
    exact (tendsto_order.1 hk₀).2 _ h2 |>.mono fun _ h => h.le
  have hchoose (N : ℕ) : ∃ x : Ici (1 : ℝ), 2 ≤ x.1 ∧ (k N ≤ κ₀ 2 → κ₀ x.1 = k N) := by
    by_cases h : k N ≤ κ₀ 2
    · obtain ⟨x, hx, he⟩ := exists_trigamma_eq (hk N) h
      exact ⟨⟨x, one_le_two.trans hx⟩, hx, fun _ => he⟩
    · exact ⟨⟨2, one_le_two⟩, le_rfl, fun hh => (h hh).elim⟩
  choose θ hθ using hchoose
  have heq : ∀ᶠ N in atTop, κ₀ (θ N).1 = k N :=
    hsmall.mono fun N h => (hθ N).2 h
  have hx₀ (N : ℕ) : 0 < (θ N).1 := zero_lt_two.trans_le (hθ N).1
  have hθ_top : Tendsto (fun N => (θ N).1) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have hB : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
    have h := (tendsto_order.1 hk₀).2 _ (inv_pos.mpr hB)
    filter_upwards [h, heq] with N hNk he
    have hlower := (bcf_trigamma_bounds (θ N).1 (hx₀ N)).1
    rw [he] at hlower
    have hle : max 1 B ≤ (θ N).1 := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hx₀ N)) (hlower.trans hNk.le)
    exact (le_max_right _ _).trans hle
  -- The integral comparison squeezes xκ to one, fixing the physical scale.
  have hprod : Tendsto (fun N => (θ N).1 * k N) atTop (𝓝 1) := by
    have hinv := tendsto_inv_atTop_zero.comp hθ_top
    have hup : Tendsto (fun N => 1 + (θ N).1⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_apply] using hinv.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [heq] with N he
      have hlo := (bcf_trigamma_bounds (θ N).1 (hx₀ N)).1
      rw [he] at hlo
      simpa only [mul_inv_cancel₀ (hx₀ N).ne'] using mul_le_mul_of_nonneg_left hlo (hx₀ N).le
    · filter_upwards [heq] with N he
      have hhi := (bcf_trigamma_bounds (θ N).1 (hx₀ N)).2
      rw [he] at hhi
      have h := mul_le_mul_of_nonneg_left hhi (hx₀ N).le
      rw [mul_add, pow_two, ← mul_assoc, mul_inv_cancel₀ (hx₀ N).ne', one_mul] at h
      exact h
  have hscale : Tendsto (fun N => m N / (θ N).1 ^ 2) atTop (𝓝 d.1) := by
    have hlim := tendsto_const_nhds (x := d.1) |>.div (hprod.pow 2) (by norm_num)
    simp only [one_pow, div_one] at hlim
    refine hlim.congr' (.of_forall fun N => ?_)
    change d.1 / ((θ N).1 * k N) ^ 2 = _
    rw [mul_pow, hk_sq]
    field_simp [(hx₀ N).ne', (hm N).ne', d.2.ne']
  refine ⟨θ, hθ_top, hscale, 6 * d.1, mul_pos (by norm_num) d.2, ?_⟩
  filter_upwards [heq] with N he
  have htime : (bcfTime d N).1 = m N * κ₀ (θ N).1 := by
    change (bcfTime d N).1 = m N * (deriv Complex.digamma ((θ N).1 : ℂ)).re
    rw [he]
    exact (mul_div_cancel₀ _ (hm N).ne').symm
  exact ⟨htime, log_bcf_argument_error d S N (θ N).1 (hθ N).1 htime⟩

end KPZErgodicity.GridTail
