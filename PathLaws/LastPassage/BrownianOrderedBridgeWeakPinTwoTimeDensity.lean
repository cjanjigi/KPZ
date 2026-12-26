module

public import PathLaws.LastPassage.BrownianOrderedBridgeConfluentPositivity
public import PathLaws.LastPassage.BrownianOrderedBridgeFiniteLaws
public import PathLaws.LastPassage.GaussianCoalescingBridgeNumerator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! Bounds for the weak-pin two-time Gaussian density. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal fwdDiff NNReal Topology

namespace PathLaws

/-- Scaling both observation vectors scales product Lebesgue measure by the
determinant factor, by `Real.map_linearMap_volume_pi_eq_smul_volume_pi`. -/
theorem map_two_time_volume_smul {n : ℕ} (a : ℝ) (ha : a ≠ 0) :
    Measure.map (fun x : Fin 2 → Fin n → ℝ => a • x) volume =
      (ENNReal.ofReal |(a ^ n)⁻¹|) ^ 2 • volume := by
  classical
  -- Scale a single observation vector using its scalar linear map.
  have hv : Measure.map (fun x : Fin n → ℝ => a • x) volume =
      ENNReal.ofReal |(a ^ n)⁻¹| • volume := by
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := a • LinearMap.id
    have hd : LinearMap.det f = a ^ n := by
      simp [f, LinearMap.det_smul]
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := f)
      (by rw [hd]; exact pow_ne_zero _ ha)
    rw [hd] at h
    convert h using 1
  let c := ENNReal.ofReal |(a ^ n)⁻¹|
  let : SigmaFinite ((volume : Measure (Fin n → ℝ)).map (fun x => a • x)) := by
    rw [hv, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
    exact SMul.sigmaFinite _
  let : SigmaFinite (c • (volume : Measure (Fin n → ℝ))) := by
    dsimp [c]
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
    exact SMul.sigmaFinite _
  -- Apply the one-vector result to each factor, then multiply their masses on rectangles.
  have h : (Measure.pi (fun _ : Fin 2 => (volume : Measure (Fin n → ℝ)))).map
      (fun x i => a • x i) = Measure.pi (fun _ : Fin 2 =>
        (volume : Measure (Fin n → ℝ)).map (fun x => a • x)) := by
    apply Measure.pi_map_pi
    intro i
    exact (show Measurable (fun x : Fin n → ℝ => a • x) from
      measurable_const_smul a).aemeasurable
  rw [← volume_pi] at h
  rw [show (fun _ : Fin 2 => (volume : Measure (Fin n → ℝ)).map (fun x => a • x)) =
    (fun _ => c • volume) by simp only [hv, c]] at h
  change Measure.map (fun (x : Fin 2 → Fin n → ℝ) i => a • x i) volume = _
  rw [h]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, c]

/-- Exact density transport under simultaneous spatial scaling of both observation
vectors, by the change-of-variables formula for `map_two_time_volume_smul`
(DV Definition 2.2). -/
theorem map_withDensity_two_time_scale {n : ℕ} (a : ℝ) (ha : 0 < a)
    (f : (Fin 2 → Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Measure.map (fun x : Fin 2 → Fin n → ℝ => a • x)
      (volume.withDensity f) =
    volume.withDensity (fun z =>
      (ENNReal.ofReal |(a ^ n)⁻¹|) ^ 2 * f (a⁻¹ • z)) := by
  let e := fun x : Fin 2 → Fin n → ℝ => a • x
  let ei := fun z : Fin 2 → Fin n → ℝ => a⁻¹ • z
  have he : Measurable e := measurable_const_smul a
  have hei : Measurable ei := measurable_const_smul a⁻¹
  have hei_e : ei ∘ e = id := by
    funext x
    simp [e, ei, smul_smul, ha.ne']
  have heq : f = (f ∘ ei) ∘ e := by rw [Function.comp_assoc, hei_e, Function.comp_id]
  have hmap : (volume.withDensity f).map e = (volume.map e).withDensity (f ∘ ei) := by
    conv_lhs => rw [heq]
    ext s hs
    rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs,
      setLIntegral_map hs ((hf.comp hei)) he]
    rfl
  rw [hmap, map_two_time_volume_smul a ha.ne', withDensity_smul_measure,
    ← withDensity_smul (ENNReal.ofReal |(a ^ n)⁻¹| ^ 2) (hf.comp hei)]
  rfl

local notation "∇_[" h "]" => (fun (g : ℝ → ℝ) (u : ℝ) => g u - g (u - h))

/-- The within-tie order in `det_partial_confluence_eq` is at most the row
index, since it counts a subset of the indices preceding that row. -/
theorem pinTieOrder_le_val {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    pinTieOrder x i ≤ i.val := by
  classical
  unfold pinTieOrder
  exact (Finset.card_filter_le _ _).trans_eq (Fin.card_Iio i)

/-- The normalized backward differences in `det_partial_confluence_eq` obey the
bounded-pin derivative estimate `iteratedDeriv_gaussianPDFReal_pin_envelope`. -/
theorem gaussian_backward_difference_pin_envelope (s : ℝ≥0) (hs : 0 < s)
    (k : ℕ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b z h : ℝ, |a| ≤ M → 0 ≤ b → b ≤ N →
      (k : ℝ) ≤ b → 0 < h → h ≤ 1 →
      |(∇_[h]^[k] (fun u => gaussianPDFReal u s z)) (a + h * b) / h ^ k| ≤
        C * (1 + |z|) ^ k * Real.exp (-z ^ 2 / (4 * s)) := by
  obtain ⟨C, hC, hbound⟩ :=
    iteratedDeriv_gaussianPDFReal_pin_envelope s hs k (M + N) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro a b z h ha hb hbN hkb hh hh1
  have hsmooth : ContDiff ℝ ∞ (fun u => gaussianPDFReal u s z) := by
    simp only [gaussianPDFReal_def]
    have hquad : ContDiff ℝ ∞ (fun u : ℝ => -(z - u) ^ 2) := by fun_prop
    have hden : (2 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hs.ne')
    exact contDiff_const.mul ((hquad.div contDiff_const fun _ => hden).exp)
  -- The mean-value point stays between the first and last shifted pins.
  rw [backwardDiff_iter_eq_fwdDiff_iter]
  obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_eq_fwdDiff_div k hsmooth
    (a + h * (b - k)) hh
  have hcM : |c| ≤ M + N := by
    have ha' := abs_le.mp ha
    have h1 : 0 ≤ h * (b - k) := mul_nonneg hh.le (sub_nonneg.mpr hkb)
    have h2 : h * b ≤ N := by nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hb]
    have hc2 : c ≤ a + h * b := by nlinarith [hc.2]
    apply abs_le.mpr
    constructor <;> linarith [hc.1]
  rw [← heq]
  exact hbound c z hcM

local notation "G[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => gaussianPDFReal (x i) s (z j)))
local notation "D[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => iteratedDeriv (pinTieOrder x i)
    (fun u => gaussianPDFReal u s (z j)) (x i)))
local notation "pin[" ε ";" x "]" => (fun i => x i + ε * (i : ℝ))
local notation "power[" ε ";" x "]" => (ε ^ (∑ i, pinTieOrder x i))

private theorem abs_det_le_of_column_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin n → ℝ) (hE : ∀ j, 0 < E j) (hM : ∀ i j, |M i j| ≤ E j) :
    |M.det| ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∏ j, E j := by
  classical
  -- Divide each column by its positive envelope before expanding the determinant.
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => M i j / E j
  have hA (i j : Fin n) : |A i j| ≤ 1 := by
    rw [show A i j = M i j / E j from rfl, abs_div, abs_of_pos (hE j)]
    exact (div_le_iff₀ (hE j)).2 (by simpa only [one_mul] using hM i j)
  have heq : (Matrix.of fun i j => E j * A i j) = M := by
    ext i j
    simp [A, mul_comm (E j), (hE j).ne']
  have hdet : |A.det| ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    simpa only [AbsoluteValue.abs_apply, Fintype.card_perm, one_pow, nsmul_eq_mul, mul_one] using
      (Matrix.det_le (abv := AbsoluteValue.abs) hA)
  have hprod : 0 ≤ ∏ j, E j := Finset.prod_nonneg fun j _ => (hE j).le
  rw [← heq, Matrix.det_mul_row, abs_mul, abs_of_nonneg hprod, mul_comm]
  exact mul_le_mul_of_nonneg_right hdet hprod

private theorem integrable_pin_majorant (s : ℝ≥0) (hs : 0 < s) (d : ℕ) :
    Integrable (fun z : ℝ => (1 + |z|) ^ d * Real.exp (-z ^ 2 / (4 * s))) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  -- The Gaussian rate is that of the centered density with variance parameter 2s.
  let c : ℝ := Real.sqrt (2 * Real.pi * (2 * (s : ℝ)))
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hI := integrable_gaussianPDFReal_mul_one_add_abs_pow (t := 2 * s) (by positivity) d
  convert hI.const_mul c using 1
  funext z
  have hden : (2 : ℝ) * (2 * s) = 4 * s := by ring
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat, hden]
  change _ = c * (c⁻¹ * Real.exp (-z ^ 2 / (4 * s)) * (1 + |z|) ^ d)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, mul_comm]

private theorem gaussian_pin_det_majorant {n : ℕ} (s : ℝ≥0) (hs : 0 < s)
    (x : Fin n → ℝ) (hx : Monotone x) :
    ∃ H : (Fin n → ℝ) → ℝ, Integrable H ∧ (∀ z, 0 ≤ H z) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : Fin n → ℝ, |G[s; pin[ε; x]; z] / power[ε; x]| ≤ H z := by
  classical
  let M : ℝ := ∑ i : Fin n, |x i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcoord (i : Fin n) : |x i| ≤ M :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  -- Take one constant and one polynomial degree for all the within-tie orders.
  choose C hC hrow using fun i : Fin n =>
    gaussian_backward_difference_pin_envelope s hs (pinTieOrder x i) M n hM (Nat.cast_nonneg n)
  let K : ℝ := 1 + ∑ i, C i
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hC i).le)
  let E (z : ℝ) := K * (1 + |z|) ^ (n - 1) * Real.exp (-z ^ 2 / (4 * s))
  have hE (z : ℝ) : 0 < E z := by dsimp [E]; positivity
  have hEi : Integrable E := by
    simpa only [E, mul_assoc] using (integrable_pin_majorant s hs (n - 1)).const_mul K
  refine ⟨fun z => (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∏ j, E (z j),
    (Integrable.fintype_prod fun _ : Fin n => hEi).const_mul _,
    fun z => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => (hE (z j)).le), ?_⟩
  intro ε hε hε1 z
  -- The exact row operation changes the normalized determinant into bounded entries.
  rw [det_partial_confluence_eq x hx (fun u j => gaussianPDFReal u s (z j)) hε]
  apply abs_det_le_of_column_bound _ _ (fun j => hE (z j))
  intro i j
  change |(∇_[ε]^[pinTieOrder x i] (fun u => gaussianPDFReal u s (z j)))
      (x i + ε * (i : ℝ)) / ε ^ pinTieOrder x i| ≤ E (z j)
  have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hk : (pinTieOrder x i : ℝ) ≤ (i : ℝ) := by exact_mod_cast pinTieOrder_le_val x i
  refine (hrow i (x i) i (z j) ε (hcoord i) (Nat.cast_nonneg _) hi hk hε hε1).trans ?_
  have hCK : C i ≤ K := by
    have hsum : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
    dsimp [K]
    linarith
  have hdegree : pinTieOrder x i ≤ n - 1 := (pinTieOrder_le_val x i).trans (by omega)
  dsimp [E]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCK (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hdegree)
      (by positivity) hK.le)
    (Real.exp_pos _).le

private theorem gaussian_middle_det_bound {n : ℕ} (q : ℝ≥0) (hq : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z w : Fin n → ℝ, |G[q; z; w]| ≤ B := by
  let C := (Real.sqrt (2 * Real.pi * (q : ℝ)))⁻¹
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∏ _j : Fin n, C,
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => hC.le), fun z w => ?_⟩
  apply abs_det_le_of_column_bound _ _ (fun _ => hC)
  intro i j
  change |gaussianPDFReal (z i) q (w j)| ≤ C
  rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact PathLaws.BridgeDisintegrationAux.gaussianPDFReal_le_normalizer _ _ _

local notation "Chamber[" n "]" =>
  Set.ofPred (fun z : Fin 2 → Fin n → ℝ => And (StrictMono (z 0)) (StrictMono (z 1)))
local notation "W[" ε ";" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z =>
    (G[s; pin[ε; x]; z 0] / power[ε; x]) * G[q; z 0; z 1] *
      (G[r; pin[ε; y]; z 1] / power[ε; y]))
local notation "L[" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z => D[s; x; z 0] * G[q; z 0; z 1] * D[r; y; z 1])

/-- Positive rank spacing in `det_partial_confluence_eq` gives strict pins for every
monotone endpoint vector. -/
theorem strictMono_rank_spacing {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {ε : ℝ} (hε : 0 < ε) : StrictMono (pin[ε; x]) := by
  intro i j hij
  have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact add_lt_add_of_le_of_lt (hx hij.le) (mul_lt_mul_of_pos_left hcast hε)

private theorem measurableSet_two_time_chamber {n : ℕ} : MeasurableSet Chamber[n] := by
  simpa only [Fin.forall_fin_two] using (DL.measurableSet_finite_ascending_observations (n := n) (k := 2))

/-- The canonical two-time Gaussian weight is measurable by continuity of its
determinants and `DL.measurableSet_finite_ascending_observations` (DV Definition 2.2). -/
theorem measurable_spaced_two_time_weight {n : ℕ} (s q r : ℝ≥0)
    (x y : Fin n → ℝ) (ε : ℝ) : Measurable (W[ε; s; q; r; x; y]) := by
  apply Measurable.indicator _ measurableSet_two_time_chamber
  apply Continuous.measurable
  unfold gaussianPDFReal
  fun_prop

/-- The confluent two-time Gaussian weight is measurable by
`continuous_gaussian_det_partial_confluence` and measurability of the strict chamber
(DV Definition 2.2). -/
theorem measurable_confluent_two_time_weight {n : ℕ} (s q r : ℝ≥0)
    (x y : Fin n → ℝ) : Measurable (L[s; q; r; x; y]) := by
  apply Measurable.indicator _ measurableSet_two_time_chamber
  have hl := (continuous_gaussian_det_partial_confluence x s).comp
    (continuous_apply (A := fun _ : Fin 2 => Fin n → ℝ) 0)
  have hr := (continuous_gaussian_det_partial_confluence y r).comp
    (continuous_apply (A := fun _ : Fin 2 => Fin n → ℝ) 1)
  have hm : Continuous (fun z : Fin 2 → Fin n → ℝ => G[q; z 0; z 1]) := by
    unfold gaussianPDFReal
    fun_prop
  exact ((hl.mul hm).mul hr).measurable

private theorem two_time_weight_tendsto {n : ℕ} (s q r : ℝ≥0) (hs : 0 < s) (hr : 0 < r)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) (z : Fin 2 → Fin n → ℝ) :
    Tendsto (fun ε : ℝ => W[ε; s; q; r; x; y] z) (𝓝[>] 0) (𝓝 (L[s; q; r; x; y] z)) := by
  by_cases hz : z ∈ Chamber[n]
  · simp only [indicator_of_mem hz]
    exact ((tendsto_gaussian_det_partial_confluence x hx (z 0) s hs).mul_const _).mul
      (tendsto_gaussian_det_partial_confluence y hy (z 1) r hr)
  · simp only [indicator_of_notMem hz]
    exact tendsto_const_nhds

private theorem eventually_small_spacing : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
  mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1, zero_lt_one, Subset.rfl⟩

private theorem two_time_weight_majorant {n : ℕ} (s q r : ℝ≥0)
    (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) :
    ∃ H : (Fin 2 → Fin n → ℝ) → ℝ, Integrable H ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z, |W[ε; s; q; r; x; y] z| ≤ H z) ∧
      ∀ z, |L[s; q; r; x; y] z| ≤ H z := by
  obtain ⟨A, hAi, hAn, hA⟩ := gaussian_pin_det_majorant s hs x hx
  obtain ⟨B, hBi, hBn, hB⟩ := gaussian_pin_det_majorant r hr y hy
  obtain ⟨M, hMn, hM⟩ := gaussian_middle_det_bound (n := n) q hq
  let H (z : Fin 2 → Fin n → ℝ) := A (z 0) * M * B (z 1)
  -- The outer bounds are separable in the two observation vectors.
  have hHi : Integrable H := by
    let h : Fin 2 → (Fin n → ℝ) → ℝ := ![fun u => A u * M, B]
    have hi : ∀ j, Integrable (h j) := by
      intro j
      fin_cases j
      · exact hAi.mul_const M
      · exact hBi
    simpa only [H, h, volume_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (Integrable.fintype_prod hi)
  have hεbound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Fin 2 → Fin n → ℝ) :
      |W[ε; s; q; r; x; y] z| ≤ H z := by
    by_cases hz : z ∈ Chamber[n]
    · rw [indicator_of_mem hz, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hA ε hε hε1 _) (hM _ _) (abs_nonneg _) (hAn _))
        (hB ε hε hε1 _) (abs_nonneg _) (mul_nonneg (hAn _) hMn)
    · rw [indicator_of_notMem hz, abs_zero]
      exact mul_nonneg (mul_nonneg (hAn _) hMn) (hBn _)
  refine ⟨H, hHi, hεbound, fun z => ?_⟩
  -- The same majorant applies at the confluent limit.
  apply le_of_tendsto (two_time_weight_tendsto s q r hs hr x y hx hy z).abs
  filter_upwards [eventually_small_spacing] with ε hε
  exact hεbound ε hε.1 hε.2 z

private theorem confluent_two_time_weight_nonneg {n : ℕ} (s q r : ℝ≥0)
    (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (z : Fin 2 → Fin n → ℝ) : 0 ≤ L[s; q; r; x; y] z := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hz : z ∈ Chamber[n]
  · rw [indicator_of_mem hz]
    exact mul_nonneg (mul_nonneg (gaussian_det_partial_confluence_nonneg x hx _ hz.1 s hs)
      (DL.brownian_chamber_det_pos q hqR _ _ hz.1 hz.2).le)
      (gaussian_det_partial_confluence_nonneg y hy _ hz.2 r hr)
  · rw [indicator_of_notMem hz]

private theorem integral_confluent_two_time_weight_pos {n : ℕ} (s q r : ℝ≥0)
    (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hL : Integrable (L[s; q; r; x; y])) :
    0 < ∫ z, L[s; q; r; x; y] z := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (integral_pos_iff_support_of_nonneg
    (confluent_two_time_weight_nonneg s q r hs hq hr x y hx hy) hL).2
  -- Pull the open product of the two boundary positivity sets back to the history space.
  let U := {u : Fin n → ℝ | StrictMono u ∧ 0 < D[s; x; u]}
  let V := {v : Fin n → ℝ | StrictMono v ∧ 0 < D[r; y; v]}
  let O : Set (Fin 2 → Fin n → ℝ) := (fun z => (z 0, z 1)) ⁻¹' (U ×ˢ V)
  have hO : IsOpen O := ((isOpen_gaussian_det_partial_confluence_pos x s).prod
    (isOpen_gaussian_det_partial_confluence_pos y r)).preimage (by fun_prop)
  obtain ⟨u, hu, hdu⟩ := exists_gaussian_det_partial_confluence_pos x hx s hs
  obtain ⟨v, hv, hdv⟩ := exists_gaussian_det_partial_confluence_pos y hy r hr
  have hOn : O.Nonempty := ⟨![u, v], ⟨hu, hdu⟩, ⟨hv, hdv⟩⟩
  refine (hO.measure_pos volume hOn).trans_le (measure_mono fun z hz => ?_)
  obtain ⟨⟨hz0, hp0⟩, ⟨hz1, hp1⟩⟩ := hz
  have hzc : z ∈ Chamber[n] := ⟨hz0, hz1⟩
  rw [Function.mem_support, indicator_of_mem hzc]
  exact (mul_pos (mul_pos hp0 (DL.brownian_chamber_det_pos q hqR _ _ hz0 hz1)) hp1).ne'

private theorem spaced_two_time_weight_law {n : ℕ} (T s t : ℝ≥0) (hT : (0 : ℝ) < T)
    (hs : 0 < s) (hst : s < t) (htT : t < T) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (ε : ℝ) (hε : 0 < ε) :
    let Wε := W[ε; s; t - s; T - t; x; y]
    let a : Fin n → ℝ := pin[ε; x]
    let b : Fin n → ℝ := pin[ε; y]
    let eval := fun (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      ![fun i => X i ⟨s, s.coe_nonneg, (hst.trans htT).le⟩,
        fun i => X i ⟨t, t.coe_nonneg, htT.le⟩]
    Integrable Wε ∧ (0 < ∫ z, Wε z) ∧
      (DL.orderedBrownianBridgeKernel T hT a ⟨b, strictMono_rank_spacing hy hε⟩).map eval =
        volume.withDensity (fun z => ENNReal.ofReal (Wε z / (∫ w, Wε w))) := by
  intro Wε a b eval
  have ha : StrictMono a := strictMono_rank_spacing hx hε
  have hb : StrictMono b := strictMono_rank_spacing hy hε
  let u : Fin 2 → ℝ≥0 := ![s, t]
  have hu0 : ∀ j, (0 : ℝ) < u j := by
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have htR : (0 : ℝ) < t := by exact_mod_cast hs.trans hst
    exact Fin.forall_fin_two.mpr ⟨hsR, htR⟩
  have hu : StrictMono u := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hst
    · exact (Nat.not_lt_zero _ hij).elim
    · exact (lt_irrefl _ hij).elim
  have huT : ∀ j, u j < T := Fin.forall_fin_two.mpr ⟨hst.trans htT, htT⟩
  have heval : eval = fun X j i => X i ⟨u j, (u j).coe_nonneg, (huT j).le⟩ := by
    funext X j
    fin_cases j <;> rfl
  have hEval : Measurable eval := by
    rw [heval]
    exact .of_eval fun j => .of_eval fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  -- Specialize the finite history formula to the two physical times.
  let c : ℝ := G[T; a; b] / (power[ε; x] * power[ε; y])
  have hc : 0 < c :=
    div_pos (DL.brownian_chamber_det_pos T hT _ _ ha hb)
      (mul_pos (pow_pos hε _) (pow_pos hε _))
  let μ := DL.orderedBrownianBridgeKernel T hT a ⟨b, hb⟩
  have hW := measurable_spaced_two_time_weight s (t - s) (T - t) x y ε
  have hDens : Measurable (fun z => ENNReal.ofReal (Wε z / c)) :=
    (hW.div_const c).ennreal_ofReal
  have hLaw : μ.map eval = volume.withDensity (fun z => ENNReal.ofReal (Wε z / c)) := by
    apply Measure.ext_of_lintegral _
    intro F hF
    rw [lintegral_map hF hEval, lintegral_withDensity_eq_lintegral_mul _ hDens hF]
    have h := DL.orderedBrownianBridgeKernel_finite_lintegral T hT a ha ⟨b, hb⟩
      u hu0 hu huT F hF
    rw [heval, h]
    have hC : MeasurableSet {z : Fin 2 → Fin n → ℝ | ∀ j, StrictMono (z j)} :=
      DL.measurableSet_finite_ascending_observations
    rw [← lintegral_indicator hC]
    apply lintegral_congr
    intro z
    have hziff : z ∈ {w : Fin 2 → Fin n → ℝ | ∀ j, StrictMono (w j)} ↔ z ∈ Chamber[n] :=
      Fin.forall_fin_two
    by_cases hz : z ∈ Chamber[n]
    · rw [indicator_of_mem (hziff.mpr hz)]
      congr 1
      apply congrArg ENNReal.ofReal
      rw [Fin.prod_univ_succ (n := 2), Fin.prod_univ_two]
      change G[s - 0; a; z 0] * (G[t - s; z 0; z 1] * G[T - t; z 1; b]) /
        G[T; a; b] = Wε z / c
      rw [tsub_zero]
      rw [gaussian_det_transpose (z 1) b]
      change _ = (W[ε; s; t - s; T - t; x; y] z) / c
      rw [indicator_of_mem hz]
      dsimp [c, a, b]
      field_simp [(pow_pos hε (∑ i, pinTieOrder x i)).ne',
        (pow_pos hε (∑ i, pinTieOrder y i)).ne',
        (DL.brownian_chamber_det_pos T hT _ _ ha hb).ne']
    · rw [indicator_of_notMem (mt hziff.mp hz)]
      change _ = ENNReal.ofReal ((W[ε; s; t - s; T - t; x; y] z) / c) * F z
      rw [indicator_of_notMem hz, zero_div, ENNReal.ofReal_zero, zero_mul]
  -- Probability mass one identifies the scaled normalizer with the integral of the weight.
  let : IsMarkovKernel (DL.orderedBrownianBridgeKernel T hT a) :=
    DL.orderedBrownianBridgeKernel_isMarkov T hT a ha
  have hmass : (∫⁻ z, ENNReal.ofReal (Wε z / c)) = 1 := by
    have h := congrArg (fun ν : Measure (Fin 2 → Fin n → ℝ) => ν univ) hLaw
    rwa [Measure.map_apply hEval MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, eq_comm] at h
  have hWn (z : Fin 2 → Fin n → ℝ) : 0 ≤ Wε z := by
    by_cases hz : z ∈ Chamber[n]
    · change 0 ≤ W[ε; s; t - s; T - t; x; y] z
      rw [indicator_of_mem hz]
      have hpos (d : ℝ≥0) (hd : 0 < d) (v w : Fin n → ℝ)
          (hv : StrictMono v) (hw : StrictMono w) : 0 < G[d; v; w] :=
        DL.brownian_chamber_det_pos d (by exact_mod_cast hd) v w hv hw
      exact (mul_pos (mul_pos (div_pos (hpos s hs a _ ha hz.1) (pow_pos hε _))
        (hpos _ (tsub_pos_of_lt hst) _ _ hz.1 hz.2))
        (div_pos (hpos _ (tsub_pos_of_lt htT) b _ hb hz.2) (pow_pos hε _))).le
    · change 0 ≤ W[ε; s; t - s; T - t; x; y] z
      rw [indicator_of_notMem hz]
  have hdI : Integrable (fun z => Wε z / c) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hW.div_const c).aestronglyMeasurable
      (ae_of_all _ fun z => div_nonneg (hWn z) hc.le)).1
    rw [hmass]
    exact ENNReal.one_ne_top
  have hWI : Integrable Wε := by
    simpa only [div_mul_cancel₀ _ hc.ne'] using hdI.mul_const c
  rw [← ofReal_integral_eq_lintegral_ofReal hdI (ae_of_all _ fun z => div_nonneg (hWn z) hc.le),
    ENNReal.ofReal_eq_one, integral_div, div_eq_iff hc.ne', one_mul] at hmass
  rw [hmass]
  exact ⟨hWI, hc, hLaw⟩

/-- The two-time limit for the unit-variance ordered bridge along canonical
strict pin spacings. The finite-history law
`DL.orderedBrownianBridgeKernel_finite_lintegral` identifies the approximating
densities, and their L¹ limit is the normalized product of the two confluent
Gaussian determinants and the middle transition determinant. This supplies
the standardized calculation for the variance-two convention in DV Definition 2.2. -/
theorem orderedBrownianBridgeKernel_weak_pin_two_time_density {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) :
    let W := fun ε : ℝ => W[ε; s; t - s; T - t; x; y]
    let L := L[s; t - s; T - t; x; y]
    let m := fun ε => ∫ z, W ε z
    let M := ∫ z, L z
    let ρ := fun z => L z / M
    let ν := volume.withDensity (fun z => ENNReal.ofReal (ρ z))
    let eval := fun (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      ![fun i => X i ⟨s, s.coe_nonneg, (hst.trans htT).le⟩,
        fun i => X i ⟨t, t.coe_nonneg, htT.le⟩]
    Integrable L ∧ 0 < M ∧
    (∀ (ε : ℝ) (hε : 0 < ε), Integrable (W ε) ∧ 0 < m ε ∧
      (DL.orderedBrownianBridgeKernel T hT (pin[ε; x])
        ⟨pin[ε; y], strictMono_rank_spacing hy hε⟩).map eval =
        volume.withDensity (fun z => ENNReal.ofReal (W ε z / m ε))) ∧
    Tendsto m (𝓝[>] 0) (𝓝 M) ∧
    Integrable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ ν univ = 1 ∧ ν (Chamber[n])ᶜ = 0 ∧
    (∀ ε : ℝ, 0 < ε → Integrable (fun z => |W ε z / m ε - ρ z|)) ∧
    Tendsto (fun ε => ∫ z, |W ε z / m ε - ρ z|) (𝓝[>] 0) (𝓝 0) := by
  intro W L m M ρ ν eval
  have hq := tsub_pos_of_lt hst
  have hr := tsub_pos_of_lt htT
  have hWm (ε : ℝ) : Measurable (W ε) :=
    measurable_spaced_two_time_weight s (t - s) (T - t) x y ε
  have hLm : Measurable L := measurable_confluent_two_time_weight s (t - s) (T - t) x y
  have hpoint (z : Fin 2 → Fin n → ℝ) : Tendsto (fun ε : ℝ => W ε z) (𝓝[>] 0) (𝓝 (L z)) :=
    two_time_weight_tendsto s (t - s) (T - t) hs hr x y hx hy z
  obtain ⟨H, hH, hWbound, hLbound⟩ :=
    two_time_weight_majorant s (t - s) (T - t) hs hq hr x y hx hy
  have hLI : Integrable L := hH.mono' hLm.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hLbound z)
  have hM : 0 < M := integral_confluent_two_time_weight_pos s (t - s) (T - t) hs hq hr x y hx hy hLI
  have hLaw (ε : ℝ) (hε : 0 < ε) := spaced_two_time_weight_law T s t hT hs hst htT x y hx hy ε hε
  -- Integrate the pointwise limit against the common envelope to obtain the normalizer.
  have hmass : Tendsto m (𝓝[>] 0) (𝓝 M) := by
    apply tendsto_integral_filter_of_dominated_convergence H
      (Eventually.of_forall fun ε => (hWm ε).aestronglyMeasurable) _ hH (ae_of_all _ hpoint)
    filter_upwards [eventually_small_spacing] with ε hε
    exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hWbound ε hε.1 hε.2 z
  have hρ : Integrable ρ := hLI.div_const M
  have hρn (z : Fin 2 → Fin n → ℝ) : 0 ≤ ρ z :=
    div_nonneg (confluent_two_time_weight_nonneg s (t - s) (T - t) hs hq hr x y hx hy z) hM.le
  refine ⟨hLI, hM, hLaw, hmass, hρ, hρn, ?_, ?_, ?_, ?_⟩
  · change (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ (ae_of_all _ hρn), ENNReal.ofReal_eq_one]
    change (∫ z, L z / M) = 1
    rw [integral_div, div_self hM.ne']
  · have hC : MeasurableSet Chamber[n] := measurableSet_two_time_chamber
    change (volume.withDensity (fun z => ENNReal.ofReal (ρ z))) (Chamber[n])ᶜ = 0
    rw [withDensity_apply _ hC.compl, ← lintegral_indicator hC.compl]
    have hz (z : Fin 2 → Fin n → ℝ) :
        ((Chamber[n])ᶜ).indicator (fun z => ENNReal.ofReal (ρ z)) z = 0 := by
      by_cases hzc : z ∈ Chamber[n]
      · exact indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using hzc) _
      · rw [indicator_of_mem (show z ∈ (Chamber[n])ᶜ from hzc)]
        change ENNReal.ofReal ((L[s; t - s; T - t; x; y] z) / M) = 0
        rw [indicator_of_notMem hzc, zero_div, ENNReal.ofReal_zero]
    simp only [hz, lintegral_zero]
  · intro ε hε
    exact (((hLaw ε hε).1.div_const (m ε)).sub hρ).abs
  -- Mass convergence keeps the approximating denominator above half the limit.
  have hhalf : ∀ᶠ ε in 𝓝[>] 0, M / 2 < m ε :=
    hmass.eventually (eventually_gt_nhds (by linarith))
  have hdiff (z : Fin 2 → Fin n → ℝ) :
      Tendsto (fun ε => |W ε z / m ε - ρ z|) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε => W ε z / m ε) (𝓝[>] 0) (𝓝 (ρ z)) :=
      (hpoint z).div hmass hM.ne'
    simpa only [sub_self, abs_zero] using (hdiv.sub_const (ρ z)).abs
  suffices Tendsto (fun ε => ∫ z, |W ε z / m ε - ρ z|) (𝓝[>] 0)
      (𝓝 (∫ _ : Fin 2 → Fin n → ℝ, (0 : ℝ))) by
    simpa only [integral_zero] using this
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => H z / (M / 2) + H z / M)
    (Eventually.of_forall fun ε =>
      (continuous_abs.measurable.comp (((hWm ε).div_const (m ε)).sub
        (hLm.div_const M))).aestronglyMeasurable)
    _ ((hH.div_const (M / 2)).add (hH.div_const M)) (ae_of_all _ hdiff)
  -- Dominate the absolute difference by the sum of the two normalized bounds.
  filter_upwards [eventually_small_spacing, hhalf] with ε hε hden
  refine ae_of_all _ fun z => ?_
  have hM2 : 0 < M / 2 := half_pos hM
  have hmε : 0 < m ε := hM2.trans hden
  change ‖|W ε z / m ε - ρ z|‖ ≤ H z / (M / 2) + H z / M
  rw [Real.norm_eq_abs, abs_abs]
  have htriangle : |W ε z / m ε - ρ z| ≤ |W ε z / m ε| + |ρ z| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (W ε z / m ε) 0 (ρ z)
  refine htriangle.trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hmε]
    exact (div_le_div_of_nonneg_right (hWbound ε hε.1 hε.2 z) hmε.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hLbound z)) hM2 hden.le)
  · rw [show ρ z = L z / M from rfl, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right (hLbound z) hM.le

end PathLaws
