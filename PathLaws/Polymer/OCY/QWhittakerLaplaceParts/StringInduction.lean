module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.OpenMoment
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringRecurrence
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringBounds
import PathLaws.Whittaker.GustafsonShiftAux

@[expose] public section

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def vDS (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (k m : ℕ) (r : Fin m → ℝ) :=
  ∑ n ∈ orderedLengths m k, vStrings q f a n r

private def vAS (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (k : ℕ) (x : ℝ)
    (m : ℕ) (p : ℝ × (Fin m → ℝ)) :=
  ∑ n ∈ orderedLengths m k, vAdd q f a k n x p

private theorem vDS_integrable (N m k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Set.Ioo (0 : ℝ) 1) {b : ℝ} {H : ℂ → ℂ} (hH : VMultiplier b a.1 H)
    (hb : b ≤ q.1 ^ (k - 1) * a.1) :
    Integrable (vDS q (vBody N q γ * H) a.1 k m) :=
  integrable_finsetSum _ fun n hn => vStrings_integrable N q γ a hH n hn hb

private theorem vAS_integrable (N m k : ℕ) (q : QParameter) (γ : PositiveTime)
    (b a : Set.Ioo (0 : ℝ) 1) {H : ℂ → ℂ} (hH : VMultiplier b.1 a.1 H)
    (hb : b.1 < q.1 ^ k * a.1) (x : Set.Ioo (0 : ℝ) 1) (hx : x = b ∨ x = a) :
    Integrable (vAS q (vBody N q γ * H) a.1 k x.1 m) (volume.prod volume) := by
  have hba := hb.trans_le (mul_le_of_le_one_left a.2.1.le (pow_le_one₀ q.2.1.le q.2.2.le))
  refine integrable_finsetSum _ fun n hn => vAdd_integrable N q γ a x hH n hn
    (hb.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one q.2.1.le q.2.2.le (Nat.sub_le _ _)) a.2.1.le)) ?_ ?_
  · rcases hx with rfl | rfl <;> exact ⟨by order, by order⟩
  · intro j
    rcases hx with rfl | rfl
    · exact (hb.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q.2.1.le q.2.2.le
        (vLength_le hn j)) a.2.1.le)).ne
    · exact (mul_lt_of_lt_one_left x.2.1 (pow_lt_one₀ q.2.1.le q.2.2 ((vMem.mp hn).2 j).ne')).ne'

private theorem vAdd_shift {m k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (b a : Set.Ioo (0 : ℝ) 1) {H : ℂ → ℂ} (hH : VMultiplier b.1 a.1 H)
    (hb : b.1 < q.1 ^ k * a.1) (n : Fin (m + 1) → ℕ) (hn : n ∈ orderedLengths (m + 1) k)
    (r : Fin (m + 1) → ℝ) (hr : Injective r) :
    let f := vBody N q γ * H
    let A := fun x t => vAdd q f a.1 k n x (t,r)
    Integrable (A b.1) ∧ Integrable (A a.1) ∧
      (∫ t, A b.1 t) - (∫ t, A a.1 t) = ∑ j, vResidue q f a.1 k n r j := by
  intro f A
  obtain ⟨hi, hi', he⟩ := openV_shift_weighted N q γ b a H hH n (vMem.mp hn).2
    (fun j => hb.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one q.2.1.le q.2.2.le (vLength_le hn j)) a.2.1.le)) r hr
  let c := vStrings q f a.1 n r * (-((q.1 : ℂ) ^ k) / vC)
  refine ⟨hi.const_mul c, hi'.const_mul c, ?_⟩
  dsimp only [A, vAdd, f, Pi.mul_apply]
  rw [integral_const_mul, integral_const_mul, ← mul_sub, he, ← mul_assoc, mul_assoc _ (_ / vC),
    div_mul_cancel₀ _ vC_ne, Finset.mul_sum]
  rfl

-- The pointwise sum of extended strings is integrated only after adding
-- the singleton contributions on the same product space.
private theorem vAS_shift {m k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (b a : Set.Ioo (0 : ℝ) 1) {H : ℂ → ℂ} (hH : VMultiplier b.1 a.1 H)
    (hb : b.1 < q.1 ^ k * a.1) (r : Fin (m + 1) → ℝ) (hr : Injective r) :
    let f := vBody N q γ * H
    let A := fun x t => vAS q f a.1 k x (m + 1) (t,r)
    Integrable (A b.1) ∧ Integrable (A a.1) ∧
      (∫ t, A b.1 t) - (∫ t, A a.1 t) +
        (∑ j, vAS q f a.1 k a.1 m (r j, r ∘ j.succAbove)) =
        (1 - (q.1 : ℂ) ^ (k + 1)) * vDS q f a.1 (k + 1) (m + 1) r := by
  intro f A
  have h := fun n hn => vAdd_shift N q γ b a hH hb n hn r hr
  refine ⟨integrable_finsetSum _ fun n hn => (h n hn).1,
    integrable_finsetSum _ fun n hn => (h n hn).2.1, ?_⟩
  dsimp only [A, vAS]
  rw [integral_finsetSum _ (fun n hn => (h n hn).1),
    integral_finsetSum _ (fun n hn => (h n hn).2.1), ← sum_sub_distrib]
  exact (congrArg (· + ∑ j, vAS q f a.1 k a.1 m (r j, r ∘ j.succAbove))
    (sum_congr rfl fun n hn => (h n hn).2.2)).trans (vRegroup q f a r hr)

/-- BCF `mukprop` after integration at a fixed number of strings. The
choice of inserted coordinate accounts for the ratio of the factorials. -/
private theorem vAS_integral_shift (N m k : ℕ) (q : QParameter) (γ : PositiveTime)
    (b a : Set.Ioo (0 : ℝ) 1) {H : ℂ → ℂ} (hH : VMultiplier b.1 a.1 H)
    (hb : b.1 < q.1 ^ k * a.1) :
    let f := vBody N q γ * H
    let A := vAS q f a.1 k
    let D := vDS q f a.1 (k + 1)
    Integrable (A b.1 (m + 1)) ∧ Integrable (A a.1 (m + 1)) ∧
    Integrable (A a.1 m) ∧ Integrable (D (m + 1)) ∧
      (∫ p, A b.1 (m + 1) p) - (∫ p, A a.1 (m + 1) p) +
        (m + 1 : ℂ) * (∫ p, A a.1 m p) =
        (1 - (q.1 : ℂ) ^ (k + 1)) * (∫ r, D (m + 1) r) := by
  intro f A D
  have hB := vAS_integrable N (m + 1) k q γ b a hH hb b (.inl rfl)
  have hA := vAS_integrable N (m + 1) k q γ b a hH hb a (.inr rfl)
  have hL := vAS_integrable N m k q γ b a hH hb a (.inr rfl)
  have hD := vDS_integrable N (m + 1) (k + 1) q γ a hH hb.le
  refine ⟨hB, hA, hL, hD, ?_⟩
  let L := fun (j : Fin (m + 1)) (r : Fin (m + 1) → ℝ) => A a.1 m (r j, r ∘ j.succAbove)
  have hi (j) : Integrable (L j) :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).integrable_comp_of_integrable hL
  have he (j) : (∫ r, L j r) = (∫ p, A a.1 m p) :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).integral_comp' (A a.1 m)
  have hs : (∫ r, ∑ j, L j r) = (m + 1 : ℂ) * (∫ p, A a.1 m p) := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  erw [← hs, integral_prod_symm _ hB, integral_prod_symm _ hA,
    ← integral_sub hB.integral_prod_right hA.integral_prod_right,
    ← integral_add (hB.integral_prod_right.sub hA.integral_prod_right)
      (integrable_finsetSum _ (fun j _ => hi j)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [PathLaws.Whittaker.GustafsonShiftAux.ae_injective_coordinates m] with r hr
  exact (vAS_shift N q γ b a hH hb r hr).2.2

private theorem vEmpty {m k : ℕ} (h : k < m ∨ (m = 0 ∧ 0 < k)) :
    orderedLengths m k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hs,hp⟩ := vMem.mp hn
  rcases h with h | ⟨rfl,h⟩
  · have ht : (∑ _ : Fin m, 1) ≤ ∑ j, n j := sum_le_sum (fun j _ => hp j)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
    omega
  · rw [Fin.sum_univ_zero] at hs
    omega

-- Dividing by m! makes consecutive singleton terms telescope.
private theorem vFactorial_sum (k : ℕ) (A B D : ℕ → ℂ) (u : ℂ)
    (h : ∀ m, B (m+1) - A (m+1) + (m + 1 : ℂ) * A m = u * D (m+1))
    (hA : A 0 = 0) (hB : B (k+1) = 0) (hA' : A (k+1) = 0) :
    (∑ m ∈ range k, B (m+1) / ((m+1).factorial : ℂ)) =
      u * ∑ m ∈ range (k+1), D (m+1) / ((m+1).factorial : ℂ) := by
  let G := fun m : ℕ => A m / (m.factorial : ℂ)
  have he (m : ℕ) : u * (D (m+1) / ((m+1).factorial : ℂ)) =
      B (m+1) / ((m+1).factorial : ℂ) - (G (m+1) - G m) := by
    rw [← mul_div_assoc, ← h, add_div, sub_div]
    have ht : (m + 1 : ℂ) * A m / ((m+1).factorial : ℂ) = G m := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_mul_left]
      exact_mod_cast Nat.succ_ne_zero m
    rw [ht]
    unfold G
    ring
  rw [mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib, sum_range_sub, sum_range_succ]
  simp only [G, hA, hA', hB, zero_div, sub_zero, add_zero]

/-- The sum of the integrated shifts in BCF `mukprop`. Each common-V
term with a new singleton cancels against the next dimension, leaving
the factor that extends the finite q-Pochhammer product. -/
private theorem vShift_sum (N k : ℕ) (hk : 0 < k) (q : QParameter) (γ : PositiveTime)
    (b a : Set.Ioo (0 : ℝ) 1) {H : ℂ → ℂ} (hH : VMultiplier b.1 a.1 H)
    (hb : b.1 < q.1 ^ k * a.1) :
    let f := vBody N q γ * H
    let A := vAS q f a.1 k
    let D := vDS q f a.1 (k + 1)
    (∀ m, Integrable (A b.1 m)) ∧ (∀ m, Integrable (D m)) ∧
    (∑ m ∈ range k, (∫ p, A b.1 (m+1) p) / ((m+1).factorial : ℂ)) =
      (1 - (q.1 : ℂ) ^ (k + 1)) *
        ∑ m ∈ range (k+1), (∫ r, D (m+1) r) / ((m+1).factorial : ℂ) := by
  intro f A D
  refine ⟨fun m => vAS_integrable N m k q γ b a hH hb b (.inl rfl),
    fun m => vDS_integrable N m (k + 1) q γ a hH hb.le, ?_⟩
  apply vFactorial_sum k (fun m => ∫ p, A a.1 m p) (fun m => ∫ p, A b.1 m p)
    (fun m => ∫ r, D m r) _ (fun m => (vAS_integral_shift N m k q γ b a hH hb).2.2.2.2)
  · simp only [A, vAS, vEmpty (.inr ⟨rfl, hk⟩), sum_empty, integral_zero]
  · simp only [A, vAS, vEmpty (.inl (Nat.lt_succ_self k)), sum_empty, integral_zero]
  · simp only [A, vAS, vEmpty (.inl (Nat.lt_succ_self k)), sum_empty, integral_zero]

end
end

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private abbrev VVertex := Set.Ioo (0 : ℝ) 1

private def vNested {k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (H : ℂ → ℂ) (c : Fin k → VVertex) (t : Fin k → ℝ) :=
  (-vC)⁻¹ ^ k * rayIntegrand N k q γ c t * ∏ j, H (vPoint (c j).1 (t j))

private def vFront (f : ℂ → ℂ) (b t : ℝ) :=
  (-vC)⁻¹ * vForm (fun z => f z / z) b t

private theorem vFirst_le {k : ℕ} (q : QParameter) (a : VVertex) (c : Fin (k + 1) → VVertex)
    (hc : ∀ i j, i < j → (c i).1 < q.1 * (c j).1) (hl : c (Fin.last k) = a) :
    (c 0).1 ≤ q.1 ^ k * a.1 := by
  induction k with
  | zero => change c 0 = a at hl; rw [hl, pow_zero, one_mul]
  | succ k ih =>
    have h := ih (fun i => c i.succ) (fun i j hij => hc _ _ (Fin.succ_lt_succ_iff.mpr hij)) hl
    rw [pow_succ', mul_assoc]
    exact (hc 0 (Fin.succ 0) (Fin.succ_pos _)).le.trans (mul_le_mul_of_nonneg_left h q.2.1.le)

private theorem vNested_integrable {k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (c : Fin (k + 1) → VVertex)
    (hc : ∀ i j, i < j → (c i).1 < q.1 * (c j).1) (hl : c (Fin.last k) = a)
    {H : ℂ → ℂ} (hH : VMultiplier (c 0).1 a.1 H) :
    Integrable (vNested N q γ H c) := by
  have hi := ((qWhittaker_last_moment_vertLines_complex N _ q γ c hc).1).const_mul ((-vC)⁻¹ ^ (k+1))
  obtain ⟨hm, _, B, hB, hbound⟩ := hH
  have hmono : Monotone (fun i => (c i).1) :=
    (show StrictMono (fun i => (c i).1) from fun i j hij =>
      (hc i j hij).trans (mul_lt_of_lt_one_left (c j).2.1 q.2.2)).monotone
  have hw (j : Fin (k+1)) : Measurable (fun t : Fin (k+1) → ℝ => H (vPoint (c j).1 (t j))) :=
    hm.comp ((vPoint_continuous _).measurable.comp (measurable_pi_apply j))
  refine (hi.norm.mul_const (B ^ (k + 1))).mono'
    (hi.aestronglyMeasurable.mul (Finset.measurable_prod _ fun j _ => hw j).aestronglyMeasurable) ?_
  apply ae_of_all
  intro t
  rw [vNested, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hbound _ ?_
  rw [ray_margin, ← hl]
  exact ⟨mul_le_mul_of_nonneg_right (hmono (Fin.zero_le _)) tan_φ_pos.le,
    mul_le_mul_of_nonneg_right (hmono (Fin.le_last _)) tan_φ_pos.le⟩

-- The first variable supplies exactly one new pair factor per later variable.
private theorem vNested_split {k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (H : ℂ → ℂ) (c : Fin (k + 1) → VVertex) (s : ℝ) (t : Fin k → ℝ) :
    vNested N q γ H c (Fin.cons s t) =
      vFront (vBody N q γ * H) (c 0).1 s *
        vNested N q γ (vNext q H (vPoint (c 0).1 s)) (fun j => c j.succ) t := by
  let p := fun j => qLaplaceContour (c (Fin.succ j)).1 (t j)
  let z := vPoint (c 0).1 s
  let Q := (q.1 : ℂ)
  let A := fun i => Q * (z - (p i).1) / (z - Q * (p i).1)
  have hr : rayIntegrand N (k+1) q γ c (Fin.cons s t) =
      vTangent s * vBody N q γ z / z *
        (rayIntegrand N k q γ (fun j => c j.succ) t * ∏ i, A i) := by
    simp only [rayIntegrand, vertMomentIntegrand, Fin.prod_univ_succ (n := k),
      Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.not_lt_zero,
      Fin.succ_pos, ite_false, ite_true, prod_const_one, mul_one]
    rw [← prod_mul_distrib]
    congr 1
    · unfold vBody
      change vTangent s * _ / (z * _) = _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · apply prod_congr rfl
      intro j _
      dsimp only [A, z, p, Q, vPoint]
      ring
  rw [vNested, hr, Fin.prod_univ_succ, vNested, vFront, vForm, Pi.mul_apply, pow_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, vNext, prod_mul_distrib, A, p, z, Q, vPoint]
  ring

private theorem vTelescope (Q x w : ℂ) (n : ℕ)
    (h : ∀ l ≤ n, x ≠ Q ^ l * w) :
    (∏ l ∈ range n, Q * (x - Q ^ l * w) / (x - Q * (Q ^ l * w))) =
      Q ^ n * ((x - w) / (x - Q ^ n * w)) := by
  induction n with
  | zero => simp [sub_ne_zero.mpr (show x ≠ w by simpa using h 0 le_rfl)]
  | succ n ih =>
    rw [prod_range_succ, ih (fun l hl => h l (hl.trans (Nat.le_succ _))),
      pow_succ', mul_assoc Q (Q ^ n)]
    have hn := sub_ne_zero.mpr (h n (Nat.le_succ _))
    simp only [div_eq_mul_inv]
    calc
      _ = (Q * Q ^ n * ((x - w) * (x - Q * (Q ^ n * w))⁻¹)) *
        ((x - Q ^ n * w) * (x - Q ^ n * w)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_one, mul_assoc Q (Q ^ n) w, mul_assoc]

private theorem vAdd_front {m k : ℕ} (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a b : VVertex) (hb : b.1 < q.1 ^ k * a.1) (H : ℂ → ℂ)
    (n : Fin m → ℕ) (hn : n ∈ orderedLengths m k) (s : ℝ) (r : Fin m → ℝ) :
    vFront (vBody N q γ * H) b.1 s *
      vStrings q (vBody N q γ * vNext q H (vPoint b.1 s)) a.1 n r =
      vAdd q (vBody N q γ * H) a.1 k n b.1 (s,r) := by
  let z := vPoint b.1 s
  let Q := (q.1 : ℂ)
  let w := fun j => vPoint a.1 (r j)
  let F := vBody N q γ
  let G := F * H
  let R := fun i => (z - w i) / (z - Q ^ n i * w i)
  have hne (i) (l : ℕ) (hl : l ≤ n i) : z ≠ Q ^ l * w i := by
    intro he
    have h := congrArg sectorMargin he
    rw [vString_margin, ray_margin] at h
    exact (mul_lt_mul_of_pos_right (hb.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one q.2.1.le q.2.2.le (hl.trans (vLength_le hn i))) a.2.1.le)) tan_φ_pos).ne h
  have hrow (i) : vRow q (F * vNext q H z) a.1 (n i) (r i) =
      vRow q G a.1 (n i) (r i) * (Q ^ n i * R i) := by
    unfold vRow
    rw [mul_assoc, ← vTelescope Q z (w i) (n i) (hne i), ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro l _
    simp only [Pi.mul_apply, vNext, G, w, Q, mul_assoc]
  have he : vStrings q (F * vNext q H z) a.1 n r =
      vStrings q G a.1 n r * (Q ^ k * ∏ i, R i) := by
    unfold vStrings
    simp_rw [hrow]
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, (vMem.mp hn).1, mul_assoc]
  rw [he]
  dsimp only [vFront, vAdd, vForm, z, G, R, F, w, Q]
  ring

private theorem vNested_one (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (H : ℂ → ℂ) (r : Fin 1 → ℝ) :
    vNested N q γ H (fun _ => a) r =
      qPochhammer q q.1 1 * vDS q (vBody N q γ * H) a.1 1 1 r := by
  have ho : orderedLengths 1 1 = {fun _ => 1} := by
    ext n
    rw [vMem, mem_singleton, Fintype.sum_unique]
    exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i default, h.1],
      fun h => by simp [h]⟩
  have hq : 1 - (q.1 : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr q.2.2).ne'
  have ht (x t : ℝ) : (qLaplaceContour x t).2 = vTangent t := rfl
  simp only [vNested, rayIntegrand, vertMomentIntegrand, Fintype.prod_unique,
    lt_self_iff_false, ite_false, mul_one, pow_one, vDS, ho, sum_singleton,
    vStrings, stringCauchy, Matrix.det_unique, Matrix.of_apply, vRow, prod_range_one,
    pow_zero, one_mul, Pi.mul_apply, vBody, qPochhammer, ht, vPoint]
  let z := vPoint a.1 (r default)
  rw [show (q.1 : ℂ) * z - z = -(1 - (q.1 : ℂ)) * z by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  field_simp [hq]
  ring

/-- Replacement proof of BCF `mukprop` with the bounded analytic factors
from earlier coordinates. Peel off the first nested V, expand the remaining
strings by induction, then cross their endpoints with the first V. -/
private theorem vNested_strings (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (c : Fin (k + 1) → VVertex)
    (hc : ∀ i j, i < j → (c i).1 < q.1 * (c j).1) (hl : c (Fin.last k) = a)
    {H : ℂ → ℂ} (hH : VMultiplier (c 0).1 a.1 H) :
    let f := vBody N q γ * H
    Integrable (vNested N q γ H c) ∧ (∀ m, Integrable (vDS q f a.1 (k+1) m)) ∧
    (∫ t, vNested N q γ H c t) =
      qPochhammer q q.1 (k+1) *
      ∑ m ∈ range (k+1), (∫ r, vDS q f a.1 (k+1) (m+1) r) / ((m+1).factorial : ℂ) := by
  induction k generalizing H with
  | zero =>
    intro f
    have he : c = fun _ => a := funext fun i => by rw [show i = Fin.last 0 by omega, hl]
    refine ⟨vNested_integrable N q γ a c hc hl hH,
      fun m => vDS_integrable N m 1 q γ a hH (vFirst_le q a c hc hl), ?_⟩
    rw [he]
    simp only [vNested_one, integral_const_mul, zero_add, sum_range_one, Nat.factorial_one,
      Nat.cast_one, div_one, f]
  | succ k ih =>
    intro f
    let b := c 0
    let d := fun i : Fin (k+1) => c i.succ
    have hd (i j : Fin (k+1)) (hij : i < j) : (d i).1 < q.1 * (d j).1 :=
      hc _ _ (Fin.succ_lt_succ_iff.mpr hij)
    have hlast : d (Fin.last k) = a := hl
    have hbd : b.1 < q.1 * (d 0).1 := hc _ _ (Fin.succ_pos _)
    have hb : b.1 < q.1 ^ (k+1) * a.1 := by
      rw [pow_succ', mul_assoc]
      exact hbd.trans_le (mul_le_mul_of_nonneg_left (vFirst_le q a d hd hlast) q.2.1.le)
    have hi := vNested_integrable N q γ a c hc hl hH
    obtain ⟨hA, hD, hshift⟩ := vShift_sum N (k+1) (Nat.succ_pos _) q γ b a hH hb
    refine ⟨hi, hD, ?_⟩
    let A := vAS q f a.1 (k+1) b.1
    let J := fun p : ℝ × (Fin (k+1) → ℝ) => vNested N q γ H c (Fin.cons p.1 p.2)
    have hinner (s : ℝ) : (∫ r, J (s,r)) =
        qPochhammer q q.1 (k+1) *
          ∑ m ∈ range (k+1), (∫ r, A (m+1) (s,r)) / ((m+1).factorial : ℂ) := by
      let H' := vNext q H (vPoint b.1 s)
      have hh := vNext_multiplier q hH (d 0).2.1 hbd s
      have hrec := (ih d hd hlast hh).2.2
      let P := vFront f b.1 s
      have hrow (m : ℕ) (r : Fin m → ℝ) :
          P * vDS q (vBody N q γ * H') a.1 (k+1) m r = A m (s,r) := by
        rw [vDS, mul_sum]
        exact sum_congr rfl fun n hn => vAdd_front N q γ a b hb H n hn s r
      have hj : (fun r => J (s,r)) = fun r => P * vNested N q γ H' d r :=
        funext fun r => vNested_split N q γ H c s r
      rw [hj, integral_const_mul, hrec, mul_left_comm P, mul_sum]
      apply congrArg (qPochhammer q (q.1 : ℂ) (k+1) * ·)
      apply sum_congr rfl
      intro m _
      rw [← mul_div_assoc, ← integral_const_mul]
      exact congrArg (· / ((m+1).factorial : ℂ)) (integral_congr_ae (ae_of_all _ (hrow _)))
    -- Split off the first Lebesgue parameter. All subsequent swaps use
    -- the joint bounds on the contracted endpoints and the new variable.
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0).symm
    have he : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k+2) => ℝ) 0).symm
    have hJ : J = vNested N q γ H c ∘ e := by
      funext p
      exact congrArg (vNested N q γ H c) (by
        change Fin.cons p.1 p.2 = Fin.insertNth (α := fun _ => ℝ) 0 p.1 p.2
        simp)
    have hJi : Integrable J (volume.prod volume) := hJ ▸ he.integrable_comp_of_integrable hi
    have hAi (m) : Integrable (A m) (volume.prod volume) := hA m
    have hsum : (∫ t, vNested N q γ H c t) = qPochhammer q q.1 (k+1) *
        ∑ m ∈ range (k+1), (∫ p, A (m+1) p) / ((m+1).factorial : ℂ) := by
      rw [← he.integral_comp' (vNested N q γ H c)]
      change (∫ p, (vNested N q γ H c ∘ e) p ∂(volume.prod volume)) = _
      rw [← hJ, integral_prod J hJi]
      simp_rw [hinner]
      rw [integral_const_mul, integral_finsetSum _
        (fun m _ => (hAi (m+1)).integral_prod_left.div_const ((m+1).factorial : ℂ))]
      apply congrArg (qPochhammer q (q.1 : ℂ) (k+1) * ·)
      refine sum_congr rfl fun m _ => ?_
      rw [integral_div, ← integral_prod _ (hAi (m+1))]
      rfl
    rw [hsum, hshift, ← mul_assoc]
    simp only [qPochhammer, prod_range_succ, ← pow_succ', f]

private theorem vVertices (k : ℕ) (q : QParameter) (a : VVertex) :
    ∃ c : Fin (k + 1) → VVertex,
      (∀ i j, i < j → (c i).1 < q.1 * (c j).1) ∧ c (Fin.last k) = a := by
  let d := q.1 / 2
  have hd : 0 < d := half_pos q.2.1
  have hdq : d < q.1 := half_lt_self q.2.1
  let c := fun i : Fin (k+1) => d ^ (k - i.val) * a.1
  have hc (i) : c i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (pow_pos hd _) a.2.1, (mul_le_of_le_one_left a.2.1.le
      (pow_le_one₀ hd.le (hdq.trans q.2.2).le)).trans_lt a.2.2⟩
  refine ⟨fun i => ⟨c i, hc i⟩, fun i j hij => ?_, Subtype.ext (by simp [c])⟩
  change c i < q.1 * c j
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hdq (hc j).1)
  unfold c
  rw [← mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le (hdq.trans q.2.2).le
    (by omega)) a.2.1.le

/-- BCF `mukprop` at zero drift, with positive ordered lengths.
The replacement strip deformation crosses the string endpoints only.
In particular it never sweeps a base past a shifted one-body pole. -/
private theorem qWhittaker_moment_open_strings (N k : ℕ) (q : QParameter)
    (γ : PositiveTime) (a : VVertex) :
    let A := fun m => @vStrings m q (vBody N q γ) a.1
    (∀ m n, n ∈ orderedLengths m k → Integrable (A m n)) ∧
    Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))) (qWhittakerLaw N q γ) ∧
    qPochhammer q q.1 k * (∑ m ∈ range (k+1),
      (∑ n ∈ orderedLengths m k, ∫ r, A m n r) / (m.factorial : ℂ)) =
      Complex.ofReal (∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ)) := by
  intro A
  have hi (m n) (hn : n ∈ orderedLengths m k) : Integrable (A m n) := by
    have h := vStrings_integrable N q γ a (vMultiplier_one _ _) n hn le_rfl
    simpa only [show vBody N q γ * (fun _ => 1) = vBody N q γ from mul_one _, A] using h
  refine ⟨hi, ?_⟩
  cases k with
  | zero =>
    -- Both empty products integrate to one on the empty coordinate space.
    obtain ⟨_, hm, he⟩ := qWhittaker_last_moment_vertLines_complex N 0 q γ (fun _ => a)
      (fun i => Fin.elim0 i)
    have ho : orderedLengths 0 0 = {fun _ => 0} := by
      ext n
      rw [vMem, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨Fin.sum_univ_zero _, fun j => Fin.elim0 j⟩⟩
    refine ⟨hm, ?_⟩
    rw [← he]
    simp only [zero_add, sum_range_one, ho, sum_singleton, Nat.factorial_zero, Nat.cast_one,
      div_one, A, vStrings, Matrix.det_isEmpty, Fin.prod_univ_zero, one_mul, qPochhammer,
      range_zero, prod_empty, pow_zero, rayIntegrand, vertMomentIntegrand]
  | succ k =>
    obtain ⟨c, hc, hl⟩ := vVertices k q a
    obtain ⟨_, hm, he⟩ := qWhittaker_last_moment_vertLines_complex N (k+1) q γ c hc
    have hs := (vNested_strings N k q γ a c hc hl (vMultiplier_one _ _)).2.2
    simp only [vNested, prod_const_one, mul_one, integral_const_mul,
      show vBody N q γ * (fun _ => 1) = vBody N q γ from mul_one _] at hs
    refine ⟨hm, ?_⟩
    rw [← he, hs, sum_range_succ', vEmpty (.inr ⟨rfl, Nat.succ_pos k⟩), sum_empty,
      zero_div, add_zero]
    apply congrArg (qPochhammer q (q.1 : ℂ) (k+1) * ·)
    apply sum_congr rfl
    intro m _
    unfold vDS A
    rw [integral_finsetSum _ (hi (m+1))]

end
end
