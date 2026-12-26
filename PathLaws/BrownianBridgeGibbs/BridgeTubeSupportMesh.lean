module

public import PathLaws.LastPassage.BrownianOrderedBridgePositivity
public import PathLaws.Brownian.FiniteTransitionDensities
public import PathLaws.BrownianBridgeGibbs.Exterior

/-! # Finite meshes and Brownian bridge tube support -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace PathLaws.DL

/-- A chord whose endpoints are close to a target is close throughout an interval
on which the target oscillates little. This is the deterministic comparison in
the final cellwise estimate of the finite-mesh support proof for Aggarwal–Huang
Definitions 2.1–2.2. -/
theorem chord_sub_target_abs_le (θ a b p₀ p₁ p δ ε : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : |a - p₀| ≤ δ) (hb : |b - p₁| ≤ δ)
    (hp₀ : |p₀ - p| ≤ ε) (hp₁ : |p₁ - p| ≤ ε) :
    |(1 - θ) * a + θ * b - p| ≤ δ + ε := by
  -- Each endpoint differs from the target value by at most the combined error.
  have ha' : |a - p| ≤ δ + ε := by
    have h₁ := abs_le.mp ha
    have h₂ := abs_le.mp hp₀
    apply abs_le.mpr
    constructor <;> linarith
  have hb' : |b - p| ≤ δ + ε := by
    have h₁ := abs_le.mp hb
    have h₂ := abs_le.mp hp₁
    apply abs_le.mpr
    constructor <;> linarith
  -- A convex combination preserves the common error bound.
  have h₀ := abs_le.mp ha'
  have h₁ := abs_le.mp hb'
  have hl₀ := mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr h₀.1)
  have hl₁ := mul_nonneg hθ₀ (sub_nonneg.mpr h₁.1)
  have hu₀ := mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr h₀.2)
  have hu₁ := mul_nonneg hθ₀ (sub_nonneg.mpr h₁.2)
  apply abs_le.mpr
  constructor <;> nlinarith

local notation "𝓦" => C(ℝ≥0, ℝ)
local instance exteriorLocallyCompact (a b : ℝ≥0) :
    LocallyCompactSpace ↥(Iic a ∪ Ici b) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- The centered segment fluctuation is independent of the entire Wiener exterior.
This is the endpoint-chord subtraction in `hasCondDistrib_segment_given_exterior`. -/
theorem indepFun_exterior_suffixNoise {a b : ℝ≥0} (hab : a < b) :
    IndepFun (fun w : 𝓦 =>
      (⟨fun v : ↥(Iic a ∪ Ici b) => w v.1, by fun_prop⟩ :
        C(↥(Iic a ∪ Ici b), ℝ)))
      (BrownianBridgeGibbs.suffixNoise hab) standardWienerPathLaw.toMeasure := by
  let E := C(↥(Iic a ∪ Ici b), ℝ)
  let S := C(Icc (a : ℝ) (b : ℝ), ℝ)
  let W := standardWienerPathLaw.toMeasure
  let O (w : 𝓦) : E := ⟨fun v => w v.1, by fun_prop⟩
  let P (w : 𝓦) : S := ⟨fun u => w ⟨u.1, a.coe_nonneg.trans u.2.1⟩, by fun_prop⟩
  let ea : ↥(Iic a ∪ Ici b) := ⟨a, Or.inl le_rfl⟩
  let eb : ↥(Iic a ∪ Ici b) := ⟨b, Or.inr le_rfl⟩
  let chord (e : E) : S :=
    ⟨fun u => e ea + (u.1 - a) / ((b : ℝ) - a) * (e eb - e ea), by fun_prop⟩
  let F (q : E × S) := q.2 - chord q.1
  have mO : Measurable O := ContinuousMap.measurable_iff_eval.mpr fun v =>
    ContinuousMap.measurable_eval v.1
  have mP : Measurable P := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ContinuousMap.measurable_eval (⟨u.1, a.coe_nonneg.trans u.2.1⟩ : ℝ≥0)
  have mC : Measurable chord := ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval ea).add (measurable_const.mul
      ((ContinuousMap.measurable_eval eb).sub (ContinuousMap.measurable_eval ea)))
  have mF : Measurable F := measurable_snd.sub (mC.comp measurable_fst)
  -- Read the joint law of the Wiener exterior and the uncentered segment.
  obtain ⟨K, hK, hKe, _, hj⟩ :=
    BrownianBridgeGibbs.hasCondDistrib_segment_given_exterior
      standardWienerPathLaw standardWienerPathLaw_isBrownian 0 hab
  let := hK
  have hj' : W.map (fun w => (O w, P w)) = (W.map O) ⊗ₘ K := by
    simpa only [zero_add] using hj
  let Z := BrownianBridgeGibbs.suffixNoise hab
  let ν : Measure S := brownianBridgeLaw (show (a : ℝ) < b from hab) 0 0 standardWienerPathLaw
  -- Subtraction removes the observed chord in each fiber, leaving the same law.
  have hF (w : 𝓦) : F (O w, P w) = Z w := by
    ext u
    rw [BrownianBridgeGibbs.suffixNoise_apply]
    change w _ - (w a + _ * (w b - w a)) = _
    ring
  have hfiber (e : E) : (K e).map (fun p => F (e, p)) = ν := by
    rw [hKe]
    change (W.map (brownianBridgePath (s := (a : ℝ)) (t := (b : ℝ)) (show (a : ℝ) < b from hab) (e ea) (e eb))).map
      (fun p => F (e, p)) = _
    have hm : Measurable (fun p => F (e, p)) := mF.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_map hm (measurable_brownianBridgePath (show (a : ℝ) < b from hab) (e ea) (e eb))]
    congr 1
    funext w
    ext u
    change (brownianBridgePath (show (a : ℝ) < b from hab) (e ea) (e eb) w - chord e) u = _
    rw [ContinuousMap.sub_apply]
    simp only [chord, brownianBridgePath,
      ContinuousMap.coe_mk, sub_zero, mul_zero, add_zero]
    ring
  -- Evaluate rectangles in the joint law and factor the constant fiber mass.
  change IndepFun O Z W
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  let D := (Prod.fst ⁻¹' A : Set (E × S)) ∩ F ⁻¹' B
  have hD : MeasurableSet D := (measurable_fst hA).inter (mF hB)
  have he : (fun w => (O w, P w)) ⁻¹' D = O ⁻¹' A ∩ Z ⁻¹' B := by
    ext w
    simp only [D, mem_preimage, mem_inter_iff, hF]
  rw [← he, ← Measure.map_apply (mO.prodMk mP) hD, hj', Measure.compProd_apply hD]
  have hν := BrownianBridgeGibbs.map_suffixNoise
    standardWienerPathLaw standardWienerPathLaw_isBrownian hab
  change W.map Z = ν at hν
  rw [← Measure.map_apply (BrownianBridgeGibbs.measurable_suffixNoise hab) hB, hν,
    ← Measure.map_apply mO hA]
  have hi (e : E) : K e (Prod.mk e ⁻¹' D) = A.indicator (fun _ => ν B) e := by
    by_cases heA : e ∈ A
    · rw [indicator_of_mem heA, ← hfiber e,
        Measure.map_apply (show Measurable (fun p => F (e, p)) from
          mF.comp (measurable_const.prodMk measurable_id)) hB]
      congr 1
      ext p
      simp only [D, mem_preimage, mem_inter_iff, heA, true_and]
    · rw [indicator_of_notMem heA, show Prod.mk e ⁻¹' D = ∅ by
        ext p
        simp only [D, mem_preimage, mem_inter_iff, heA, false_and, mem_empty_iff_false],
        measure_empty]
  simp_rw [hi]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- The centered fluctuation on a physical subinterval has positive small-ball
mass, by `map_suffixNoise` and `centered_bridge_ball_zero_pos`. -/
theorem suffixNoise_ball_zero_pos {a b : ℝ≥0} (hab : a < b) {r : ℝ} (hr : 0 < r) :
    0 < standardWienerPathLaw.toMeasure
      (BrownianBridgeGibbs.suffixNoise hab ⁻¹' Metric.ball 0 r) := by
  let W := standardWienerPathLaw.toMeasure
  let d := b - a
  have hd : (0 : ℝ) < d := tsub_pos_iff_lt.mpr hab
  have hcast : (d : ℝ) = (b : ℝ) - a := NNReal.coe_sub hab.le
  let B := brownianBridgePath (show (a : ℝ) < b from hab) 0 0
  let Z := brownianBridgePath hd 0 0
  -- The translated time variable has the same range of elapsed times.
  have hf (w : 𝓦) : B w ∈ Metric.ball 0 r ↔ Z w ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
      ContinuousMap.norm_lt_iff _ hr, ContinuousMap.norm_lt_iff _ hr]
    have he (u : Icc (a : ℝ) (b : ℝ)) (v : Icc (0 : ℝ) (d : ℝ))
        (hv : (v : ℝ) = (u : ℝ) - a) : B w u = Z w v := by
      have hae : (⟨(u : ℝ) - a, sub_nonneg.mpr u.2.1⟩ : ℝ≥0) =
          ⟨(v : ℝ) - 0, sub_nonneg.mpr v.2.1⟩ := by
        apply Subtype.ext
        change (u : ℝ) - a = (v : ℝ) - 0
        rw [sub_zero, hv]
      have hde : (⟨(b : ℝ) - a, sub_nonneg.mpr (show (a : ℝ) ≤ b from hab.le)⟩ : ℝ≥0) =
          ⟨(d : ℝ) - 0, sub_nonneg.mpr hd.le⟩ := by
        apply Subtype.ext
        change (b : ℝ) - a = (d : ℝ) - 0
        rw [sub_zero, hcast]
      change w ⟨_, _⟩ - ((u : ℝ) - a) / ((b : ℝ) - a) * w ⟨_, _⟩ + 0 +
        ((u : ℝ) - a) / ((b : ℝ) - a) * (0 - 0) =
        w ⟨_, _⟩ - ((v : ℝ) - 0) / ((d : ℝ) - 0) * w ⟨_, _⟩ + 0 +
        ((v : ℝ) - 0) / ((d : ℝ) - 0) * (0 - 0)
      rw [hae, hde]
      simp only [sub_zero, add_zero, mul_zero, hv, hcast]
    constructor
    · intro h v
      let u : Icc (a : ℝ) (b : ℝ) := ⟨(v : ℝ) + a, by
        constructor
        · linarith [v.2.1]
        · linarith [v.2.2]⟩
      rw [← he u v (by change (v : ℝ) = (v : ℝ) + a - a; ring)]
      exact h u
    · intro h u
      let v : Icc (0 : ℝ) (d : ℝ) := ⟨(u : ℝ) - a, by
        rw [hcast]
        exact ⟨sub_nonneg.mpr u.2.1, sub_le_sub_right u.2.2 _⟩⟩
      rw [he u v rfl]
      exact h v
  -- Transport the positive ball under the sampler and the native residual law.
  have hZ := centered_bridge_ball_zero_pos d hd hr
  change 0 < W.map Z (Metric.ball 0 r) at hZ
  have hm : MeasurableSet (Metric.ball (0 : C(Icc (0 : ℝ) (d : ℝ), ℝ)) r) :=
    Metric.isOpen_ball.measurableSet
  have hmB : MeasurableSet (Metric.ball (0 : C(Icc (a : ℝ) (b : ℝ), ℝ)) r) :=
    Metric.isOpen_ball.measurableSet
  rw [Measure.map_apply (measurable_brownianBridgePath hd 0 0) hm] at hZ
  rw [← Measure.map_apply (BrownianBridgeGibbs.measurable_suffixNoise hab) hmB,
    BrownianBridgeGibbs.map_suffixNoise _ standardWienerPathLaw_isBrownian hab]
  change 0 < W.map B (Metric.ball 0 r)
  rw [Measure.map_apply (measurable_brownianBridgePath (show (a : ℝ) < b from hab) 0 0) hmB]
  convert hZ using 2
  exact Set.ext hf

/-- On finitely many disjoint segment interiors, the residual tubes multiply
the mass of any jointly exterior event. The factors come from
`indepFun_exterior_suffixNoise`. -/
theorem measure_inter_suffixNoise_tubes {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ≥0) (hab : ∀ i, a i < b i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (A : Set 𝓦) (r : ι → ℝ)
    (hA : ∀ i ∈ s, ∃ U : Set C(↥(Iic (a i) ∪ Ici (b i)), ℝ),
      MeasurableSet U ∧ A = (fun w : 𝓦 =>
        (⟨fun v : ↥(Iic (a i) ∪ Ici (b i)) => w v.1, by fun_prop⟩ :
          C(↥(Iic (a i) ∪ Ici (b i)), ℝ))) ⁻¹' U) :
    let W := standardWienerPathLaw.toMeasure
    W (A ∩ {w | ∀ i ∈ s, BrownianBridgeGibbs.suffixNoise (hab i) w ∈ Metric.ball 0 (r i)}) =
      W A * ∏ i ∈ s, W (BrownianBridgeGibbs.suffixNoise (hab i) ⁻¹' Metric.ball 0 (r i)) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let E := C(↥(Iic (a i) ∪ Ici (b i)), ℝ)
    let O (w : 𝓦) : E := ⟨fun v => w v.1, by fun_prop⟩
    obtain ⟨U, mU, hU⟩ := hA i (Finset.mem_insert_self i s)
    -- Every other residual is a measurable function of this segment's exterior.
    have hex (j : ι) (hj : j ∈ s) :
        ∃ F : E → C(Icc (a j : ℝ) (b j : ℝ), ℝ), Measurable F ∧
          ∀ w, F (O w) = BrownianBridgeGibbs.suffixNoise (hab j) w := by
      have hout (t : ℝ≥0) (ht : t ∈ Icc (a j) (b j)) : t ∈ Iic (a i) ∪ Ici (b i) := by
        rcases hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
            (fun e => hi (e ▸ hj)) with h | h
        · exact Or.inr (h.trans ht.1)
        · exact Or.inl (ht.2.trans h)
      let ea : ↥(Iic (a i) ∪ Ici (b i)) := ⟨a j, hout _ ⟨le_rfl, (hab j).le⟩⟩
      let eb : ↥(Iic (a i) ∪ Ici (b i)) := ⟨b j, hout _ ⟨(hab j).le, le_rfl⟩⟩
      let v (u : Icc (a j : ℝ) (b j : ℝ)) : ℝ≥0 := ⟨u.1, (a j).coe_nonneg.trans u.2.1⟩
      let z (u : Icc (a j : ℝ) (b j : ℝ)) : ↥(Iic (a i) ∪ Ici (b i)) :=
        ⟨v u, hout _ ⟨u.2.1, u.2.2⟩⟩
      have hz : Continuous z :=
        ((continuous_subtype_val.subtype_mk _) : Continuous v).subtype_mk _
      let F (e : E) : C(Icc (a j : ℝ) (b j : ℝ), ℝ) :=
        ⟨fun u => e (z u) - e ea - (u.1 - a j) / ((b j : ℝ) - a j) * (e eb - e ea),
          by fun_prop⟩
      refine ⟨F, ContinuousMap.measurable_iff_eval.mpr (fun u => ?_), fun w => ?_⟩
      · exact ((ContinuousMap.measurable_eval (z u)).sub
          (ContinuousMap.measurable_eval ea)).sub (measurable_const.mul
          ((ContinuousMap.measurable_eval eb).sub (ContinuousMap.measurable_eval ea)))
      · ext u
        rw [BrownianBridgeGibbs.suffixNoise_apply]
        rfl
    choose F mF hF using hex
    let D : Set E := U ∩ {e | ∀ j ∈ s, ∀ hj : j ∈ s, F j hj e ∈ Metric.ball 0 (r j)}
    have mD : MeasurableSet D := mU.inter (by
      simp only [ofPred_forall]
      exact s.measurableSet_biInter fun j hj =>
        MeasurableSet.iInter fun h => mF j h Metric.isOpen_ball.measurableSet)
    have he : O ⁻¹' D =
        A ∩ {w | ∀ j ∈ s, BrownianBridgeGibbs.suffixNoise (hab j) w ∈ Metric.ball 0 (r j)} := by
      ext w
      rw [hU]
      simp only [D, mem_preimage, mem_inter_iff, mem_ofPred_eq, hF]
      apply and_congr_right
      intro _
      exact ⟨fun h j hj => h j hj hj, fun h j hj _ => h j hj⟩
    -- Factor off this segment while preserving the other tubes and the exterior event.
    have hm := (indepFun_exterior_suffixNoise (hab i)).measure_inter_preimage_eq_mul
      D (Metric.ball 0 (r i)) mD Metric.isOpen_ball.measurableSet
    change standardWienerPathLaw.toMeasure (O ⁻¹' D ∩ _) = _ at hm
    rw [he, ih (fun j hj k hk => hdisj j (Finset.mem_insert_of_mem hj) k
      (Finset.mem_insert_of_mem hk)) (fun j hj => hA j (Finset.mem_insert_of_mem hj))] at hm
    rw [Finset.prod_insert hi, mul_comm (standardWienerPathLaw.toMeasure
      (BrownianBridgeGibbs.suffixNoise (hab i) ⁻¹' Metric.ball 0 (r i))), ← mul_assoc]
    convert hm using 1
    congr 1
    ext w
    simp only [Finset.mem_insert, forall_eq_or_imp, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    tauto

private theorem wiener_grid_pos (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) (q : Fin (n + 1) → ℝ) (hq : q 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    0 < standardWienerPathLaw.toMeasure {w | ∀ i, |w (τ i) - q i| < δ} := by
  let G (i : Fin n) := gaussianReal 0 (τ i.succ - τ i.castSucc)
  -- Strict time steps give Gaussian increment laws equivalent to Lebesgue measure.
  let (i : Fin n) : (G i).IsOpenPosMeasure := ⟨fun U hU hne => by
    intro hz
    exact (hU.measure_pos (volume : Measure ℝ) hne).ne'
      (gaussianReal_absolutelyContinuous' 0
        (tsub_pos_iff_lt.mpr (hτ i.castSucc_lt_succ)).ne' hz)⟩
  let C (z : Fin n → ℝ) (i : Fin (n + 1)) := Fin.partialSum z i
  have hC (i : Fin (n + 1)) : Continuous (fun z => C z i) := by
    induction i using Fin.induction with
    | zero => simpa only [C, Fin.partialSum_zero] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))
    | succ i ih =>
      simp only [C, Fin.partialSum_succ]
      exact ih.add (continuous_apply i)
  let D := {v : Fin (n + 1) → ℝ | ∀ i, |v i - q i| < δ}
  have hD : IsOpen D := by
    simp only [D, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const
  have hm : Measurable (fun w : 𝓦 => fun i => w (τ i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i)
  -- The increments of the desired grid values give a point in the open preimage.
  let z (i : Fin n) := q i.succ - q i.castSucc
  have hz (i : Fin (n + 1)) : C z i = q i := by
    induction i using Fin.induction with
    | zero => rw [show C z 0 = Fin.partialSum z 0 from rfl, Fin.partialSum_zero, hq]
    | succ i ih =>
      change Fin.partialSum z i.succ = _
      rw [Fin.partialSum_succ, show Fin.partialSum z i.castSucc = _ from ih]
      dsimp [z]
      ring
  have hne : (C ⁻¹' D).Nonempty := ⟨z, by
    change ∀ i, |C z i - q i| < δ
    simp only [hz, sub_self, abs_zero, hδ, implies_true]⟩
  have hcont : Continuous C := continuous_pi hC
  have hlaw := BridgeDisintegrationAux.finite_grid_scaled_level_law standardWienerPathLaw
    standardWienerPathLaw_isBrownian 1 n τ hτ.monotone h0 0
  simp only [NNReal.coe_one, Real.sqrt_one, one_mul, zero_add] at hlaw
  change 0 < standardWienerPathLaw.toMeasure ((fun w : 𝓦 => fun i => w (τ i)) ⁻¹' D)
  rw [← Measure.map_apply hm hD.measurableSet, hlaw]
  change 0 < (Measure.pi G).map C D
  rw [Measure.map_apply hcont.measurable hD.measurableSet]
  exact (hD.preimage hcont).measure_pos (Measure.pi G) hne

/-- A strict mesh simultaneously admits small Wiener grid errors and small
centered segment fluctuations. This combines `finite_grid_scaled_level_law`
with `measure_inter_suffixNoise_tubes`. -/
theorem wiener_grid_and_suffixNoise_tubes_pos (n : ℕ) (τ : Fin (n + 1) → ℝ≥0)
    (hτ : StrictMono τ) (h0 : τ 0 = 0) (q : Fin (n + 1) → ℝ) (hq : q 0 = 0)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    0 < standardWienerPathLaw.toMeasure
      {w | (∀ j, |w (τ j) - q j| < δ) ∧
        ∀ i : Fin n, BrownianBridgeGibbs.suffixNoise (hτ i.castSucc_lt_succ) w ∈
          Metric.ball 0 ρ} := by
  let A : Set 𝓦 := {w | ∀ j, |w (τ j) - q j| < δ}
  have hA : 0 < standardWienerPathLaw.toMeasure A := wiener_grid_pos n τ hτ h0 q hq hδ
  let a (i : Fin n) := τ i.castSucc
  let b (i : Fin n) := τ i.succ
  have hab (i : Fin n) : a i < b i := hτ i.castSucc_lt_succ
  have hdisj (i j : Fin n) (hij : i ≠ j) : b i ≤ a j ∨ b j ≤ a i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hτ.monotone (show i.succ ≤ j.castSucc from by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt h))
    · exact Or.inr (hτ.monotone (show j.succ ≤ i.castSucc from by
        change j.val + 1 ≤ i.val
        exact Nat.succ_le_of_lt h))
  -- All grid evaluations are exterior observations for each segment.
  have hobs (i : Fin n) : ∃ U : Set C(↥(Iic (a i) ∪ Ici (b i)), ℝ),
      MeasurableSet U ∧ A = (fun w : 𝓦 =>
        (⟨fun v : ↥(Iic (a i) ∪ Ici (b i)) => w v.1, by fun_prop⟩ :
          C(↥(Iic (a i) ∪ Ici (b i)), ℝ))) ⁻¹' U := by
    let v (j : Fin (n + 1)) : ↥(Iic (a i) ∪ Ici (b i)) := ⟨τ j, by
      rcases le_or_gt j i.castSucc with h | h
      · exact Or.inl (hτ.monotone h)
      · exact Or.inr (hτ.monotone (show i.succ ≤ j from Nat.succ_le_of_lt h))⟩
    refine ⟨{e | ∀ j, |e (v j) - q j| < δ}, ?_, rfl⟩
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval (v j)).sub measurable_const))
        measurable_const
  -- Factor the tube masses, each strictly positive.
  have h := measure_inter_suffixNoise_tubes Finset.univ a b hab
    (fun i _ j _ => hdisj i j) A (fun _ => ρ) (fun i _ => hobs i)
  simp only [Finset.mem_univ, true_implies] at h
  change 0 < standardWienerPathLaw.toMeasure
    (A ∩ {w | ∀ i, BrownianBridgeGibbs.suffixNoise (hab i) w ∈ Metric.ball 0 ρ})
  rw [h]
  exact pos_iff_ne_zero.mpr (mul_ne_zero hA.ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ => (suffixNoise_ball_zero_pos (hab i) hρ).ne'))


end PathLaws.DL
