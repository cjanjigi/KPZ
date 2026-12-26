module
public import PathLaws.LastPassage.CHRaisedBridgeTubes
public import PathLaws.LastPassage.CHBridgeMaximumReflection

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace PathLaws.DL

/-- The raised bridge bound in Corwin–Hammond Lemma 5.9, (37). The paper cites
Brownian bridge formulas; Lean derives strict survival in
`ch_centered_bridge_strict_survival` and uses `ch_raised_bridge_tubes` for
avoidance. -/
theorem ch_raised_bridge_acceptance {T : NNReal} (hT : (0 : ℝ) < T)
    {K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    (x y : Fin (n+1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hwall : ∀ t, f t ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (T : ℝ)) :
    let z (i : Fin (n+1)) := max (x (Fin.last n)) (y (Fin.last n)) + K * (T : ℝ) +
      (2 * (i.val : ℝ) + 1) * Real.sqrt T
    let μ := Measure.pi (fun i =>
      (brownianBridgeLaw hT (z i) (z i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    ENNReal.ofReal ((1 - 2 * Real.exp (-2)) ^ (n+1)) ≤
      μ {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ i t, f t < P i t} := by
  classical
  let E := C(Icc (0 : ℝ) (T : ℝ), ℝ)
  let μ : Measure E := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let a := Real.sqrt T
  let L : Set E := {p | ∀ t, -a < p t}
  let U : Set E := {p | ∀ t, p t < a}
  let S : Set E := {p | ∀ t, |p t| < a}
  have hL : MeasurableSet L := by
    apply IsOpen.measurableSet
    simpa [L, Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Ioi (-a)) from isOpen_Ioi))
  have hU : MeasurableSet U := by
    apply IsOpen.measurableSet
    simpa [U, Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (T : ℝ))
        (show IsOpen (Iio a) from isOpen_Iio))
  have hS : S = L ∩ U := by
    ext p
    simp only [S, L, U, mem_ofPred_eq, mem_inter_iff, abs_lt]
    exact forall_and
  -- The strict one-sided survival formula also gives the upper wall by symmetry.
  have hsurv : μ L = ENNReal.ofReal (1 - Real.exp (-2)) := by
    have h := ch_centered_bridge_strict_survival T hT a (Real.sqrt_pos.2 hT)
    have he : -2 * a ^ 2 / (T : ℝ) = -2 := by
      dsimp [a]
      rw [Real.sq_sqrt hT.le]
      field_simp
    rw [he] at h
    exact h
  have hsym : μ U = μ L := by
    have hn := ch_centered_bridge_negation T hT
    change μ.map (fun p => -p) = μ at hn
    rw [← hn, Measure.map_apply (by fun_prop) hL]
    congr 1
    ext p
    simp only [U, L, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h t
      change -a < -p t
      have ht := h t
      linarith
    · intro h t
      have ht := h t
      change -a < -p t at ht
      linarith
  -- The union bound for the two complements yields the strict tube mass.
  have hreal : 1 - 2 * Real.exp (-2) ≤ μ.real S := by
    have hi := measureReal_union_add_inter (μ := μ) (s := L) (t := U) hU
    have hb : μ.real (L ∪ U) ≤ 1 := by
      simpa [Measure.real] using (measureReal_mono (μ := μ) (subset_univ (L ∪ U)))
    have hv : μ.real L = 1 - Real.exp (-2) := by
      rw [Measure.real, hsurv, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    rw [hS]
    have hvr : μ.real U = μ.real L := congrArg ENNReal.toReal hsym
    change μ.real U = μ.real L at hvr
    linarith
  have hscalar : ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤ μ S := by
    calc
      _ ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal hreal
      _ = μ S := ENNReal.ofReal_toReal (measure_ne_top μ S)
  let z (i : Fin (n+1)) := max (x (Fin.last n)) (y (Fin.last n)) + K * (T : ℝ) +
    (2 * (i.val : ℝ) + 1) * Real.sqrt T
  let ν (i : Fin (n+1)) : Measure E := brownianBridgeLaw hT (z i) (z i) standardWienerPathLaw
  let R (i : Fin (n+1)) : Set E := {p | ∀ t, |p t - z i| < a}
  -- Translate the centered strict tube to each equal-endpoint bridge.
  have hshift (i : Fin (n+1)) : ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤ ν i (R i) := by
    have hm : MeasurableSet (R i) := by
      apply IsOpen.measurableSet
      have heq : R i = {p : E | ∀ t, p t ∈ Ioo (z i - a) (z i + a)} := by
        ext p
        simp only [R, mem_ofPred_eq, mem_Ioo, abs_lt]
        constructor <;> intro h t <;> have := h t <;> constructor <;> linarith
      rw [heq]
      simpa [Set.range_subset_iff] using
        (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (0 : ℝ) (T : ℝ))
          (isOpen_Ioo : IsOpen (Ioo (z i - a) (z i + a))))
    have hn := ch_bridge_constant_endpoint_shift T hT (z i)
    change μ.map (fun p => p + ContinuousMap.const _ (z i)) = ν i at hn
    rw [← hn, Measure.map_apply (by fun_prop) hm]
    convert hscalar using 1
    congr 1
    ext p
    change (∀ t, |(p t + z i) - z i| < a) ↔ ∀ t, |p t| < a
    simp
  have hbase : 0 ≤ 1 - 2 * Real.exp (-2) := by
    have he := Real.add_one_le_exp 2
    have hp := Real.exp_pos (-2)
    have hm : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  -- Independence multiplies the scalar bounds; the deterministic tubes avoid.
  change ENNReal.ofReal ((1 - 2 * Real.exp (-2)) ^ (n+1)) ≤ (Measure.pi ν) {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ i t, f t < P i t}
  calc
    _ = (ENNReal.ofReal (1 - 2 * Real.exp (-2))) ^ (n+1) := ENNReal.ofReal_pow hbase _
    _ = ∏ _i : Fin (n+1), ENNReal.ofReal (1 - 2 * Real.exp (-2)) := by simp
    _ ≤ ∏ i, ν i (R i) := Finset.prod_le_prod fun i _ => hshift i
    _ = (Measure.pi ν) (univ.pi R) := (Measure.pi_pi _ _).symm
    _ ≤ (Measure.pi ν) {P | (∀ t, StrictMono (fun i => P i t)) ∧ ∀ i t, f t < P i t} := by
      apply measure_mono
      intro P hP
      have h := (ch_raised_bridge_tubes (l := 0) (r := T) hT hK x y hx hy f (by simpa using hwall)).2.2 P
      apply h
      intro i t
      simpa [z, a] using hP i (mem_univ i) t

end PathLaws.DL
