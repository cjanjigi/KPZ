module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquare
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareCoordinateVector
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareCoordinateIncrementEvent
public import PathLaws.Frozen.KS.UnitSquareChaining.UnitSquareChainingSup
public import PathLaws.KolmogorovChentsov.SquareDyadicLogScale
public import PathLaws.Provider.KS.UnitSquareChaining.UnitSquareChainingTailAux

/-! The unit-square tail bound of Dunlap–Sørensen, using Dauvergne–Virág chaining. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

-- Extend the translation from the origin square by projecting onto the target square.
private noncomputable def squareTranslation (a b : ℝ) (x : ℝ × ℝ) : ↥(unitSquare a b) :=
  let u := Set.projIcc a (a + 1) (by linarith) (a + x.1)
  let v := Set.projIcc b (b + 1) (by linarith) (b + x.2)
  ⟨(u, v), ⟨⟨u.property.1, v.property.1⟩, ⟨u.property.2, v.property.2⟩⟩⟩

private theorem continuous_squareTranslation (a b : ℝ) : Continuous (squareTranslation a b) := by
  apply Continuous.subtype_mk
  exact ((continuous_projIcc.comp (continuous_const.add continuous_fst)).subtype_val).prodMk
    ((continuous_projIcc.comp (continuous_const.add continuous_snd)).subtype_val)

private theorem squareTranslation_val (a b : ℝ) (x : ℝ × ℝ)
    (hx : x.1 ∈ Set.Icc (0 : ℝ) 1) (hy : x.2 ∈ Set.Icc (0 : ℝ) 1) :
    (squareTranslation a b x).val = (a + x.1, b + x.2) := by
  have hax : a + x.1 ∈ Set.Icc a (a + 1) :=
    ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hby : b + x.2 ∈ Set.Icc b (b + 1) :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  simp only [squareTranslation, Set.projIcc_of_mem _ hax, Set.projIcc_of_mem _ hby]

private theorem sub_mem_origin_interval {a x : ℝ} (hx : x ∈ Set.Icc a (a + 1)) :
    x - a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem squareChainingG_pos {z : unitInterval} (hz : 0 < (z : ℝ)) :
    0 < unitSquareChainingG z := by
  rw [unitSquareChainingG, ite_eq_right hz.ne']
  exact mul_pos (Real.sqrt_pos.2 hz) (Real.rpow_pos_of_pos
    (Real.log_pos ((lt_div_iff₀ hz).2 (by linarith only [z.property.2]))) _)

private theorem squareChainingG_nonneg (z : unitInterval) : 0 ≤ unitSquareChainingG z := by
  rcases z.property.1.eq_or_lt with hz | hz
  · rw [unitSquareChainingG, ite_eq_left hz.symm]
  · exact (squareChainingG_pos hz).le

-- Compare the dyadic modulus weight to the paper's weight at the same distance.
private theorem squareChaining_log_comparison (z : unitInterval) :
    Real.sqrt (z : ℝ) * (1 + |Real.log (z : ℝ)|) ^ ((2 : ℝ) / 3) ≤
      (1 / Real.log 2) ^ ((2 : ℝ) / 3) * unitSquareChainingG z := by
  rcases z.property.1.eq_or_lt with hz | hz
  · rw [unitSquareChainingG, ite_eq_left hz.symm, ← hz, Real.sqrt_zero, zero_mul, mul_zero]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlog := Real.log_nonpos hz.le z.property.2
  have hbase : 1 + |Real.log (z : ℝ)| ≤ (1 / Real.log 2) * Real.log (2 / (z : ℝ)) := by
    rw [abs_of_nonpos hlog, one_div, ← div_eq_inv_mul, le_div_iff₀ hlog2,
      Real.log_div (by norm_num) hz.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlog2_le) (neg_nonneg.mpr hlog)]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + |Real.log (z : ℝ)|)
    hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [Real.mul_rpow (by positivity)
    (Real.log_nonneg ((le_div_iff₀ hz).2 (by linarith only [z.property.2])))] at hpow
  rw [unitSquareChainingG, ite_eq_right hz.ne', ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)

private theorem squareChaining_max_weight (x y : unitInterval) :
    Real.sqrt (max (x : ℝ) (y : ℝ)) *
      (1 + |Real.log (max (x : ℝ) (y : ℝ))|) ^ ((2 : ℝ) / 3) ≤
      (1 / Real.log 2) ^ ((2 : ℝ) / 3) * (unitSquareChainingG x + unitSquareChainingG y) := by
  rcases le_total (x : ℝ) (y : ℝ) with h | h
  · rw [max_eq_right h]
    exact (squareChaining_log_comparison y).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (squareChainingG_nonneg x)) (by positivity))
  · rw [max_eq_left h]
    exact (squareChaining_log_comparison x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (squareChainingG_nonneg y)) (by positivity))

private theorem squareChaining_den_pos {a b : ℝ} {p q : ↥(unitSquare a b)}
    (hpq : p ≠ q) (x y : unitInterval)
    (hx : (x : ℝ) = |q.val.1 - p.val.1|) (hy : (y : ℝ) = |q.val.2 - p.val.2|) :
    0 < unitSquareChainingG x + unitSquareChainingG y := by
  by_cases h : q.val.1 = p.val.1
  · have h' : q.val.2 ≠ p.val.2 :=
      fun he => hpq (Subtype.ext (Prod.ext h.symm he.symm))
    have hypos : 0 < (y : ℝ) := by rw [hy, abs_pos, sub_ne_zero]; exact h'
    exact add_pos_of_nonneg_of_pos (squareChainingG_nonneg x) (squareChainingG_pos hypos)
  · have hxpos : 0 < (x : ℝ) := by rw [hx, abs_pos, sub_ne_zero]; exact h
    exact add_pos_of_pos_of_nonneg (squareChainingG_pos hxpos) (squareChainingG_nonneg y)

private theorem squareChaining_dyadic_step (k : ℕ) :
    Real.sqrt (1 / (2 : ℝ) ^ k) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact congrArg ((2 : ℝ) ^ ·) (by ring)

private theorem squareChaining_dyadic_mem (k n : ℕ) (hn : n ≤ 2 ^ k) :
    (n : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast hn

private theorem squareChaining_dyadic_next (k i : ℕ) :
    ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k = (i : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
  rw [Nat.cast_add, Nat.cast_one, add_div]

/-- The unit-square case of Dunlap–Sørensen's `lem:chaining` gives the tail
in `eq:sIbd` (KS-E47 and KS-E51), using Dauvergne–Virág Lemma 3.3.
The constants depend only on the two constants in the coordinate increment bound. -/
theorem unitSquareChaining_tail_provider (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
      ∀ (a b : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → C(↥(unitSquare a b), ℝ)), Measurable H →
        (∀ (i : Fin 2) (p : ↥(unitSquare a b)) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1),
          ∀ hq : p.val + u • unitSquareCoordinateVector i ∈ unitSquare a b,
            ∀ (m : ℝ) (hm : 0 ≤ m),
              P (unitSquareCoordinateIncrementEvent H i p ⟨u, hu0, hu1⟩ hq ⟨m, hm⟩) ≤
                ENNReal.ofReal (C * Real.exp (-c * m ^ ((3 : ℝ) / 2)))) →
        ∀ m : ℝ, 0 ≤ m →
          P {ω | ENNReal.ofReal m ≤ unitSquareChainingSup (H ω)} ≤
            ENNReal.ofReal (C' * Real.exp (-c' * m ^ ((3 : ℝ) / 2))) := by
  obtain ⟨A, β, _, hβ, htail⟩ := squareDyadicEdgeEvent_tail C c hC hc
  obtain ⟨D, hD, hmodulus⟩ := squareDyadic_log_modulus
  let B := (1 / Real.log 2) ^ ((2 : ℝ) / 3)
  have hB : 0 < B := by dsimp [B]; positivity
  let s := 1 / (2 * (D * B))
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨max 1 A, β * s ^ ((3 : ℝ) / 2), lt_of_lt_of_le zero_lt_one (le_max_left ..),
    by positivity, ?_⟩
  intro a b Ω _ P _ H hH hIncrement m hm
  rcases hm.eq_or_lt with hm | hm
  · -- The zero threshold only needs total mass one.
    rw [← hm, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) A)))
  -- Translate the field so its evaluations agree with the origin-square dyadic grid.
  let F (x : ℝ × ℝ) (ω : Ω) := H ω (squareTranslation a b x)
  have hEval (x : ℝ × ℝ) : Measurable (F x) :=
    (continuous_eval_const (squareTranslation a b x)).measurable.comp hH
  have hEdge (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1))
      (r : ℝ) (hr : 0 ≤ r) :
      P.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
        if d.val = 0 then
          |F (((i.val + 1 : ℕ) : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω -
            F ((i.val : ℝ) / 2 ^ k, (j.val : ℝ) / 2 ^ k) ω|
        else
          |F ((j.val : ℝ) / 2 ^ k, ((i.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
            F ((j.val : ℝ) / 2 ^ k, (i.val : ℝ) / 2 ^ k) ω|} ≤
        C * Real.exp (-c * r ^ ((3 : ℝ) / 2)) := by
    let u : ℝ := 1 / (2 : ℝ) ^ k
    have hu0 : 0 < u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 := by
      simpa only [u, Nat.cast_one] using
        (squareChaining_dyadic_mem k 1 (Nat.one_le_pow k 2 (by norm_num))).2
    have hi := squareChaining_dyadic_mem k i.val i.isLt.le
    have hj := squareChaining_dyadic_mem k j.val (Nat.lt_succ_iff.mp j.isLt)
    have hn := squareChaining_dyadic_mem k (i.val + 1) i.isLt
    -- On either orientation the translated far endpoint is the positive coordinate step.
    have hTranslated (x y : ℝ × ℝ)
        (he : (squareTranslation a b y).val =
          (squareTranslation a b x).val + u • unitSquareCoordinateVector d) :
        P.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) < |F y ω - F x ω|} ≤
          C * Real.exp (-c * r ^ ((3 : ℝ) / 2)) := by
      have hq : (squareTranslation a b x).val + u • unitSquareCoordinateVector d ∈
          unitSquare a b := he ▸ (squareTranslation a b y).property
      have hy : (⟨(squareTranslation a b x).val + u • unitSquareCoordinateVector d, hq⟩ :
          ↥(unitSquare a b)) = squareTranslation a b y := Subtype.ext he.symm
      have hstep : Real.sqrt u = (2 : ℝ) ^ (-(k : ℝ) / 2) := squareChaining_dyadic_step k
      have hweak := hIncrement d (squareTranslation a b x) u hu0 hu1 hq r hr
      unfold unitSquareCoordinateIncrementEvent at hweak
      rw [hy, hstep] at hweak
      exact real_measure_strict_event_le P (fun ω => |F y ω - F x ω|) _ _
        (by positivity) hweak
    fin_cases d
    · simp only [ite_true]
      apply hTranslated
      rw [squareTranslation_val _ _ _ hn hj, squareTranslation_val _ _ _ hi hj,
        squareChaining_dyadic_next]
      change (a + ((i.val : ℝ) / 2 ^ k + u), b + (j.val : ℝ) / 2 ^ k) =
        (a + (i.val : ℝ) / 2 ^ k + u * 1, b + (j.val : ℝ) / 2 ^ k + u * 0)
      simp only [mul_one, mul_zero, add_zero, add_assoc]
    · simp only [Nat.one_ne_zero, ite_false]
      apply hTranslated
      rw [squareTranslation_val _ _ _ hj hn, squareTranslation_val _ _ _ hj hi,
        squareChaining_dyadic_next]
      change (a + (j.val : ℝ) / 2 ^ k, b + ((i.val : ℝ) / 2 ^ k + u)) =
        (a + (j.val : ℝ) / 2 ^ k + u * 0, b + (i.val : ℝ) / 2 ^ k + u * 1)
      simp only [mul_one, mul_zero, add_zero, add_assoc]
  let E := ⋃ (k : ℕ) (d : Fin 2) (i : Fin (2 ^ k)) (j : Fin (2 ^ k + 1)),
    squareDyadicEdgeEvent F (s * m) k d i j
  -- The dyadic edge union supplies the stretched-exponential probability bound.
  have hE : P.real E ≤ A * Real.exp (-β * (s * m) ^ ((3 : ℝ) / 2)) :=
    (htail P F (fun x _ _ => hEval x) hEdge (s * m) (mul_nonneg hs.le hm.le)).2
  -- Outside the edge union the deterministic chain bounds every distinct-pair ratio.
  have hSup (ω : Ω) (hω : ω ∉ E) : unitSquareChainingSup (H ω) ≤ ENNReal.ofReal (m / 2) := by
    have hContinuous : Continuous (fun x => F x ω) :=
      (H ω).continuous.comp (continuous_squareTranslation a b)
    unfold unitSquareChainingSup
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    dsimp only
    let x : unitInterval := ⟨|q.val.1 - p.val.1|, abs_nonneg _, by
      simpa only [Real.dist_eq, add_sub_cancel_left] using
        Real.dist_le_of_mem_Icc (x' := a) (y' := a + 1)
          ⟨q.property.1.1, q.property.2.1⟩ ⟨p.property.1.1, p.property.2.1⟩⟩
    let y : unitInterval := ⟨|q.val.2 - p.val.2|, abs_nonneg _, by
      simpa only [Real.dist_eq, add_sub_cancel_left] using
        Real.dist_le_of_mem_Icc (x' := b) (y' := b + 1)
          ⟨q.property.1.2, q.property.2.2⟩ ⟨p.property.1.2, p.property.2.2⟩⟩
    change ENNReal.ofReal (|H ω q - H ω p| / (unitSquareChainingG x + unitSquareChainingG y)) ≤ _
    have hBack (p : ↥(unitSquare a b)) :
        squareTranslation a b (p.val.1 - a, p.val.2 - b) = p := by
      apply Subtype.ext
      rw [squareTranslation_val _ _ _ (sub_mem_origin_interval ⟨p.property.1.1, p.property.2.1⟩)
        (sub_mem_origin_interval ⟨p.property.1.2, p.property.2.2⟩)]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    have hPair := hmodulus F (s * m) (mul_nonneg hs.le hm.le) ω hContinuous.continuousOn hω
      (q.val.1 - a) (q.val.2 - b) (p.val.1 - a) (p.val.2 - b)
      (sub_mem_origin_interval ⟨q.property.1.1, q.property.2.1⟩)
      (sub_mem_origin_interval ⟨q.property.1.2, q.property.2.2⟩)
      (sub_mem_origin_interval ⟨p.property.1.1, p.property.2.1⟩)
      (sub_mem_origin_interval ⟨p.property.1.2, p.property.2.2⟩)
    dsimp only [F] at hPair
    rw [hBack q, hBack p, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hPair
    have hWeight := squareChaining_max_weight x y
    have hDen := squareChaining_den_pos hpq x y rfl rfl
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hDen).2
    calc
      _ ≤ D * (s * m) * (B * (unitSquareChainingG x + unitSquareChainingG y)) :=
        hPair.trans (mul_le_mul_of_nonneg_left hWeight (by positivity))
      _ = _ := by
        dsimp only [s]
        field_simp
  -- Leave a factor of two so the weak supremum event still lies inside the edge union.
  have hSubset : {ω | ENNReal.ofReal m ≤ unitSquareChainingSup (H ω)} ⊆ E := by
    intro ω hω
    by_contra hnot
    have hHalf : ENNReal.ofReal (m / 2) < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith only [hm])
    exact (not_le_of_gt hHalf) ((show ENNReal.ofReal m ≤ unitSquareChainingSup (H ω) from hω).trans
      (hSup ω hnot))
  calc
    _ ≤ P E := measure_mono hSubset
    _ = ENNReal.ofReal (P.real E) := (ENNReal.ofReal_toReal (measure_ne_top P E)).symm
    _ ≤ ENNReal.ofReal (A * Real.exp (-β * (s * m) ^ ((3 : ℝ) / 2))) :=
      ENNReal.ofReal_le_ofReal hE
    _ ≤ _ := by
      rw [Real.mul_rpow hs.le hm.le, ← mul_assoc, neg_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 A)
        (Real.exp_pos _).le)

end PathLaws
end
