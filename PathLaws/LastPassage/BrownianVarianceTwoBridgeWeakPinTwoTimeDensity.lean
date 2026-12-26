module

public import PathLaws.LastPassage.BrownianOrderedBridgeWeakPinTwoTimeDensity
public import PathLaws.LastPassage.AiryBridgeRepresentationLaw
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-! Two-time densities for variance-two ordered bridges at physical pins and times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws

open LastPassage.AiryBridgeRepresentationLaw

local notation "G[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => gaussianPDFReal (x i) s (z j)))
local notation "D[" s ";" x ";" z "]" =>
  Matrix.det (Matrix.of (fun i j => iteratedDeriv (pinTieOrder x i)
    (fun u => gaussianPDFReal u s (z j)) (x i)))
local notation "pin[" ε ";" x "]" => (fun i => x i + ε * (i : ℝ))
local notation "power[" ε ";" x "]" => (ε ^ (∑ i, pinTieOrder x i))
local notation "Chamber[" n "]" =>
  Set.ofPred (fun z : Fin 2 → Fin n → ℝ => StrictMono (z 0) ∧ StrictMono (z 1))
local notation "W[" δ ";" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z =>
    (G[s; pin[δ; x]; z 0] / power[δ; x]) * G[q; z 0; z 1] *
      (G[r; pin[δ; y]; z 1] / power[δ; y]))
local notation "L[" s ";" q ";" r ";" x ";" y "]" =>
  Set.indicator (Chamber[_]) (fun z => D[s; x; z 0] * G[q; z 0; z 1] * D[r; y; z 1])
local notation "J[" a ";" n "]" => (|(a ^ n)⁻¹| ^ 2 : ℝ)
local notation "read[" T ";" s ";" t ";" hsT ";" htT "]" =>
  (fun (X : Fin _ → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
    ![fun i => X i (Subtype.mk (s : ℝ) (And.intro (NNReal.coe_nonneg s) hsT)),
      fun i => X i (Subtype.mk (t : ℝ) (And.intro (NNReal.coe_nonneg t) htT))])

private theorem map_withDensity_two_time_scale_real {n : ℕ} (a : ℝ) (ha : 0 < a)
    (f : (Fin 2 → Fin n → ℝ) → ℝ) (hf : Measurable f) :
    (volume.withDensity (fun z => ENNReal.ofReal (f z))).map (fun z => a • z) =
      volume.withDensity (fun z => ENNReal.ofReal (J[a; n] * f (a⁻¹ • z))) := by
  rw [map_withDensity_two_time_scale a ha _ hf.ennreal_ofReal]
  simp only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (abs_nonneg _)]

private theorem integral_two_time_scale {n : ℕ} (a : ℝ) (ha : 0 < a)
    (f : (Fin 2 → Fin n → ℝ) → ℝ) (hf : Measurable f) (hfi : Integrable f) :
    Integrable (fun z => J[a; n] * f (a⁻¹ • z)) ∧
      (∫ z, J[a; n] * f (a⁻¹ • z)) = ∫ z, f z := by
  let e := fun z : Fin 2 → Fin n → ℝ => a • z
  let g := fun z : Fin 2 → Fin n → ℝ => f (a⁻¹ • z)
  let c := ENNReal.ofReal J[a; n]
  have hJ : 0 < J[a; n] := by positivity
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hJ).ne'
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : volume.map e = c • volume := by
    rw [map_two_time_volume_smul a ha.ne']
    simp only [c, ENNReal.ofReal_pow (abs_nonneg _)]
  have he : Measurable e := measurable_const_smul a
  have hg : Measurable g := hf.comp (measurable_const_smul a⁻¹)
  have hge : g ∘ e = f := by
    funext z
    simp [g, e, smul_smul, ha.ne']
  -- Pull the test back along spatial scaling, then express the mapped volume
  -- as a constant multiple of physical Lebesgue measure.
  have hgi : Integrable g (volume.map e) :=
    (integrable_map_measure hg.aestronglyMeasurable he.aemeasurable).2 (hge.symm ▸ hfi)
  have hgvol : Integrable g volume := by
    rw [hvol, integrable_smul_measure hc hc'] at hgi
    exact hgi
  refine ⟨hgvol.const_mul _, ?_⟩
  have hint := integral_map (μ := volume) he.aemeasurable hg.aestronglyMeasurable (f := g)
  change (∫ z, g z ∂volume.map e) = ∫ z, (g ∘ e) z at hint
  rw [hge, hvol, integral_smul_measure] at hint
  change (∫ z, J[a; n] * g z) = _
  rw [integral_const_mul]
  simpa only [c, ENNReal.toReal_ofReal hJ.le, smul_eq_mul] using hint

private theorem map_varianceTwoBridgeLaw_two_time {n : ℕ} (T s t : ℝ≥0)
    (hT : (0 : ℝ) < T) (hsT : (s : ℝ) ≤ T) (htT : (t : ℝ) ≤ T)
    (x y : {z : Fin n → ℝ // StrictMono z}) :
    let a := Real.sqrt 2
    let eval := read[T; s; t; hsT; htT]
    (varianceTwoBridgeLaw T hT x y).map eval =
      ((DL.orderedBrownianBridgeKernel T hT (fun i => x.1 i / a)
        ⟨fun i => y.1 i / a, fun _ _ hij => div_lt_div_of_pos_right (y.2 hij)
          (Real.sqrt_pos.2 (by norm_num))⟩).map eval).map (fun z => a • z) := by
  intro a eval
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => a • X i
  have hS : Measurable S := .of_eval fun i =>
    (measurable_const_smul a).comp (measurable_pi_apply i)
  have hEval : Measurable eval := .of_eval fun j => .of_eval fun i => by
    fin_cases j
    · exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    · exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hE : Measurable (fun z : Fin 2 → Fin n → ℝ => a • z) := measurable_const_smul a
  -- Evaluation at each clock commutes with scaling the paths.
  have hcomm : eval ∘ S = (fun z => a • z) ∘ eval := by
    funext X j i
    fin_cases j <;> rfl
  rw [varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT x y,
    Measure.map_map hEval hS, Measure.map_map hE hEval, hcomm]

/-- The canonical strict approximants at physical pins have the two-time
Lebesgue density obtained by dividing the pins and spacing by √2, then
rescaling both observation vectors by √2 at the same clocks. This uses
`varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel` and the unit-variance
density (DV Definition 2.2). -/
theorem varianceTwoBridgeLaw_spaced_two_time_density {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) (ε : ℝ) (hε : 0 < ε) :
    let a := Real.sqrt 2
    let x' := fun i => x i / a
    let y' := fun i => y i / a
    let W := W[ε / a; s; t - s; T - t; x'; y']
    let m := ∫ z, W z
    let p := fun z => J[a; n] * (W (a⁻¹ • z) / m)
    let eval := read[T; s; t; (hst.trans htT).le; htT.le]
    Integrable W ∧ 0 < m ∧ Integrable p ∧
      (varianceTwoBridgeLaw T hT ⟨pin[ε; x], strictMono_rank_spacing hx hε⟩
        ⟨pin[ε; y], strictMono_rank_spacing hy hε⟩).map eval =
        volume.withDensity (fun z => ENNReal.ofReal (p z)) := by
  intro a x' y' W m p eval
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hx' : Monotone x' := fun _ _ hij => div_le_div_of_nonneg_right (hx hij) ha.le
  have hy' : Monotone y' := fun _ _ hij => div_le_div_of_nonneg_right (hy hij) ha.le
  have hδ : 0 < ε / a := div_pos hε ha
  obtain ⟨_, _, hLaw, _⟩ :=
    orderedBrownianBridgeKernel_weak_pin_two_time_density T s t hT hs hst htT x' y' hx' hy'
  obtain ⟨hW, hm, hlaw⟩ := hLaw (ε / a) hδ
  have hf : Measurable (fun z => W z / m) :=
    (measurable_spaced_two_time_weight s (t - s) (T - t) x' y' (ε / a)).div_const m
  refine ⟨hW, hm, (integral_two_time_scale a ha _ hf (hW.div_const m)).1, ?_⟩
  -- Dividing the physical pin vector also divides the spacing along the ranks.
  have hpin (v : Fin n → ℝ) :
      (fun i => (v i + ε * (i : ℝ)) / a) =
        (fun i => v i / a + (ε / a) * (i : ℝ)) := by
    funext i
    rw [add_div, mul_div_right_comm]
  rw [map_varianceTwoBridgeLaw_two_time T s t hT (hst.trans htT).le htT.le]
  change (((DL.orderedBrownianBridgeKernel T hT
      (fun i => (x i + ε * (i : ℝ)) / a)
      ⟨fun i => (y i + ε * (i : ℝ)) / a, _⟩).map eval).map (fun z => a • z)) = _
  have hyPin : (⟨fun i => (y i + ε * (i : ℝ)) / a,
      fun _ _ hij => div_lt_div_of_pos_right (strictMono_rank_spacing hy hε hij) ha⟩ :
      {v : Fin n → ℝ // StrictMono v}) =
      ⟨pin[ε / a; y'], strictMono_rank_spacing hy' hδ⟩ := Subtype.ext (hpin y)
  -- Identify the divided endpoints in the standardized finite law, then
  -- transfer its density to physical Lebesgue measure.
  rw [hyPin, hpin x, hlaw]
  exact map_withDensity_two_time_scale_real a ha _ hf

private theorem tendsto_div_nhdsWithin_pos (a : ℝ) (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ε / a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  have hcont : Continuous (fun ε : ℝ => ε / a) := continuous_id.div_const a
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact ⟨(hcont.tendsto' 0 0 (zero_div _)).mono_left nhdsWithin_le_nhds,
    hpos.mono fun ε hε => div_pos hε ha⟩

/-- At the physical clocks, the two-time densities of the variance-two bridges
with canonical strict pin spacings converge in L¹ to the spatially rescaled
confluent density, with Jacobian (√2)⁻²ⁿ. Its probability mass lies in the two
strict chambers, and spatial rescaling preserves the L¹ distance exactly.
This derives the two-time limit for the variance convention of DV Definition 2.2
from `orderedBrownianBridgeKernel_weak_pin_two_time_density` and
`varianceTwoBridgeLaw_spaced_two_time_density`. -/
theorem varianceTwoBridgeLaw_weak_pin_two_time_density {n : ℕ}
    (T s t : ℝ≥0) (hT : (0 : ℝ) < T) (hs : 0 < s) (hst : s < t) (htT : t < T)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) :
    let a := Real.sqrt 2
    let x' := fun i => x i / a
    let y' := fun i => y i / a
    let W := fun δ : ℝ => W[δ; s; t - s; T - t; x'; y']
    let L := L[s; t - s; T - t; x'; y']
    let m := fun δ => ∫ z, W δ z
    let M := ∫ z, L z
    let ρ := fun z => L z / M
    let p := fun ε z => J[a; n] * (W (ε / a) (a⁻¹ • z) / m (ε / a))
    let p₀ := fun z => J[a; n] * ρ (a⁻¹ • z)
    let ν := volume.withDensity (fun z => ENNReal.ofReal (p₀ z))
    let eval := read[T; s; t; (hst.trans htT).le; htT.le]
    Integrable L ∧ 0 < M ∧
    (∀ (ε : ℝ) (hε : 0 < ε), Integrable (W (ε / a)) ∧ 0 < m (ε / a) ∧ Integrable (p ε) ∧
      (varianceTwoBridgeLaw T hT ⟨pin[ε; x], strictMono_rank_spacing hx hε⟩
        ⟨pin[ε; y], strictMono_rank_spacing hy hε⟩).map eval =
        volume.withDensity (fun z => ENNReal.ofReal (p ε z))) ∧
    Tendsto (fun ε => m (ε / a)) (𝓝[>] 0) (𝓝 M) ∧
    Integrable p₀ ∧ (∀ z, 0 ≤ p₀ z) ∧ ν univ = 1 ∧ ν (Chamber[n])ᶜ = 0 ∧
    (∀ ε : ℝ, 0 < ε →
      Integrable (fun z => |W (ε / a) z / m (ε / a) - ρ z|) ∧
      Integrable (fun z => |p ε z - p₀ z|) ∧
      (∫ z, |p ε z - p₀ z|) = ∫ z, |W (ε / a) z / m (ε / a) - ρ z|) ∧
    Tendsto (fun ε => ∫ z, |p ε z - p₀ z|) (𝓝[>] 0) (𝓝 0) := by
  intro a x' y' W L m M ρ p p₀ ν eval
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hJ : 0 ≤ J[a; n] := sq_nonneg _
  have hx' : Monotone x' := fun _ _ hij => div_le_div_of_nonneg_right (hx hij) ha.le
  have hy' : Monotone y' := fun _ _ hij => div_le_div_of_nonneg_right (hy hij) ha.le
  -- Use the unit-variance limit at divided endpoints with the original clock gaps.
  obtain ⟨hL, hM, _, hm, hρ, hρn, hmass, hsupp, hDiffI, hL1⟩ :=
    orderedBrownianBridgeKernel_weak_pin_two_time_density T s t hT hs hst htT x' y' hx' hy'
  have hρm : Measurable ρ :=
    (measurable_confluent_two_time_weight s (t - s) (T - t) x' y').div_const M
  have hp₀ : Integrable p₀ := (integral_two_time_scale a ha ρ hρm hρ).1
  have hp₀n (z : Fin 2 → Fin n → ℝ) : 0 ≤ p₀ z := mul_nonneg hJ (hρn (a⁻¹ • z))
  let e := fun z : Fin 2 → Fin n → ℝ => a • z
  have he : Measurable e := measurable_const_smul a
  have hν : (volume.withDensity (fun z => ENNReal.ofReal (ρ z))).map e = ν :=
    map_withDensity_two_time_scale_real a ha ρ hρm
  have hνmass : ν univ = 1 := by
    rw [← hν, Measure.map_apply he MeasurableSet.univ, preimage_univ]
    exact hmass
  have hνsupp : ν (Chamber[n])ᶜ = 0 := by
    -- Positive spatial scaling preserves each strict chamber in both directions.
    have hstrict (w : Fin n → ℝ) : StrictMono (a • w) ↔ StrictMono w :=
      ⟨fun h _ _ hij => lt_of_mul_lt_mul_left (h hij) ha.le,
        fun h _ _ hij => mul_lt_mul_of_pos_left (h hij) ha⟩
    have hpre : e ⁻¹' (Chamber[n])ᶜ = (Chamber[n])ᶜ := by
      ext z
      change (¬ (StrictMono (a • z 0) ∧ StrictMono (a • z 1))) ↔
        (¬ (StrictMono (z 0) ∧ StrictMono (z 1)))
      rw [hstrict, hstrict]
    have hC : MeasurableSet (Chamber[n]) := by
      simpa only [Fin.forall_fin_two] using
        (DL.measurableSet_finite_ascending_observations (n := n) (k := 2))
    rw [← hν, Measure.map_apply he hC.compl, hpre]
    exact hsupp
  -- The Jacobian can be factored out of the absolute density difference,
  -- so the physical and standardized L¹ distances are equal at each spacing.
  have hdist (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun z => |W (ε / a) z / m (ε / a) - ρ z|) ∧
      Integrable (fun z => |p ε z - p₀ z|) ∧
      (∫ z, |p ε z - p₀ z|) = ∫ z, |W (ε / a) z / m (ε / a) - ρ z| := by
    let f := fun z => |W (ε / a) z / m (ε / a) - ρ z|
    have hfi : Integrable f := hDiffI (ε / a) (div_pos hε ha)
    have hfm : Measurable f :=
      (((measurable_spaced_two_time_weight s (t - s) (T - t) x' y' (ε / a)).div_const
        (m (ε / a))).sub hρm).abs
    have hscale :
        (fun z => |p ε z - p₀ z|) = fun z => J[a; n] * f (a⁻¹ • z) := by
      funext z
      change |J[a; n] * (W (ε / a) (a⁻¹ • z) / m (ε / a)) -
        J[a; n] * ρ (a⁻¹ • z)| = J[a; n] * f (a⁻¹ • z)
      rw [← mul_sub, abs_mul, abs_of_nonneg hJ]
    rw [hscale]
    exact ⟨hfi, integral_two_time_scale a ha f hfm hfi⟩
  have hspacing := tendsto_div_nhdsWithin_pos a ha
  refine ⟨hL, hM, fun ε hε =>
    varianceTwoBridgeLaw_spaced_two_time_density T s t hT hs hst htT x y hx hy ε hε,
    hm.comp hspacing, hp₀, hp₀n, hνmass, hνsupp, hdist, ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hL1.comp hspacing).congr' (hpos.mono fun ε hε => (hdist ε hε).2.2.symm)

end PathLaws
