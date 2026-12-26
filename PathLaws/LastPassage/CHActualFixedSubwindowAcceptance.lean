module

public import PathLaws.LastPassage.AiryBrownianSliceAbsoluteContinuity
public import PathLaws.LastPassage.CHStoppedMelonCentralEstimates
public import PathLaws.LastPassage.CHFixedSubwindowAcceptanceFiber
public import PathLaws.LastPassage.CHMelonUniformHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open scoped ENNReal

namespace PathLaws.DL

/-- The deterministic interval in Corwin–Hammond Proposition 3.5 satisfies
the stopping-domain test of Definition 2.4: each test event is constant. -/
theorem ch_fixed_window_stopping_domain {N k : ℕ} {T U V : ℝ}
    (l r : ℝ) :
    MeasurableSet[MeasurableSpace.comap
      (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) U V l r)
      inferInstance]
      {_X : Fin (N + 1) → C(Icc U V, ℝ) | -T ≤ l ∧ r ≤ T} := by
  by_cases h : -T ≤ l ∧ r ≤ T
  · have heq : {X : Fin (N + 1) → C(Icc U V, ℝ) | -T ≤ l ∧ r ≤ T} = univ := by
      ext X
      exact iff_true_intro h
    rw [heq]
    exact MeasurableSet.univ
  · have heq : {X : Fin (N + 1) → C(Icc U V, ℝ) | -T ≤ l ∧ r ≤ T} = ∅ := by
      ext X
      exact iff_false_intro h
    rw [heq]
    exact @MeasurableSet.empty _ (MeasurableSpace.comap
      (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) U V l r) inferInstance)

/-- The arbitrary-cut estimate `ch_bridge_subwindow_acceptance_low_tail` from the
extension of Corwin–Hammond Lemma 5.15 also holds on a physical interval
`[l,r]`. The free mass in the denominator is the whole-window acceptance. -/
theorem ch_bridge_subwindow_acceptance_low_tail_physical
    {n : ℕ} {l s t r : ℝ} (hls : l < s) (hst : s < t) (htr : t < r)
    (x y : Fin (n + 1) → ℝ) (w : C(Icc l r, ℝ)) (q : ℝ≥0∞) :
    let free := Measure.pi fun i =>
      (brownianBridgeLaw (hls.trans (hst.trans htr)) (x i) (y i)
        standardWienerPathLaw : Measure C(Icc l r, ℝ))
    let D := {p : Fin (n + 1) → C(Icc l r, ℝ) |
      (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, w u < p 0 u}
    let inc : Icc s t → Icc l r := fun u =>
      ⟨u, hls.le.trans u.2.1, u.2.2.trans htr.le⟩
    let A := fun p : Fin (n + 1) → C(Icc l r, ℝ) =>
      (Measure.pi fun i => (brownianBridgeLaw hst
        (p i (inc ⟨s, le_rfl, hst.le⟩))
        (p i (inc ⟨t, hst.le, le_rfl⟩)) standardWienerPathLaw :
          Measure C(Icc s t, ℝ)))
        {z | (∀ u, StrictMono (fun i => z i u)) ∧ ∀ u, w (inc u) < z 0 u}
    0 < free D → (cond free D) {p | A p < q} ≤ q / free D := by
  intro free D inc A hpos
  -- Subtract the outer origin from both cuts and the right endpoint.
  have hs₀ : 0 < s - l := sub_pos.mpr hls
  have hst₀ : s - l < t - l := sub_lt_sub_right hst l
  have ht₀ : t - l < r - l := sub_lt_sub_right htr l
  have hlr := hls.trans (hst.trans htr)
  have hR := hs₀.trans (hst₀.trans ht₀)
  have hl : l + 0 = l := add_zero l
  have hr : l + (r - l) = r := by ring
  have hs : l + (s - l) = s := by ring
  have ht : l + (t - l) = t := by ring
  let E := chGapShiftRowsEquiv l hl hr (n + 1)
  let shift := chGapShiftTime l hl hr
  let w₀ := w.comp shift
  let inc₀ : Icc (s - l) (t - l) → Icc (0 : ℝ) (r - l) := fun u =>
    ⟨u, hs₀.le.trans u.2.1, u.2.2.trans ht₀.le⟩
  let free₀ := Measure.pi fun i =>
    (brownianBridgeLaw hR (x i) (y i) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (r - l), ℝ))
  let D₀ := {p : Fin (n + 1) → C(Icc (0 : ℝ) (r - l), ℝ) |
    (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, w₀ u < p 0 u}
  let A₀ := fun p : Fin (n + 1) → C(Icc (0 : ℝ) (r - l), ℝ) =>
    (Measure.pi fun i => (brownianBridgeLaw hst₀
      (p i (inc₀ ⟨s - l, le_rfl, hst₀.le⟩))
      (p i (inc₀ ⟨t - l, hst₀.le, le_rfl⟩)) standardWienerPathLaw :
        Measure C(Icc (s - l) (t - l), ℝ)))
      {z | (∀ u, StrictMono (fun i => z i u)) ∧ ∀ u, w₀ (inc₀ u) < z 0 u}
  -- The clock lemmas take a real-domain wall. Projection gives the same
  -- wall at every physical time at which either event evaluates it.
  let f : ℝ → ℝ := fun u => w (projIcc l r hlr.le u)
  have hw (u : Icc l r) : f u = w u := congrArg w (projIcc_val hlr.le u)
  have hw₀ (u : Icc (0 : ℝ) (r - l)) : f (l + u) = w₀ u := hw (shift u)
  have hwCut (u : Icc s t) : f u = w (inc u) := hw (inc u)
  have hwCut₀ (u : Icc (s - l) (t - l)) : f (l + u) = w₀ (inc₀ u) := hw₀ (inc₀ u)
  -- Order and wall clearance pull back, including at the endpoints.
  have hD : E ⁻¹' D₀ = D := by
    simpa only [hw, hw₀] using! ch_gap_shift_clear_wall_preimage l hl hr n f
  -- Evaluate the translated free law on the avoidance event for the normalizer.
  have hfree : free.map E = free₀ :=
    map_shiftRows_bridgeLaw hR hlr l hl hr (n + 1) x y standardWienerPathLaw
  have hmass : free₀ D₀ = free D := by
    rw [← hfree, E.map_apply, hD]
  have hD₀ : E.symm ⁻¹' D = D₀ := by
    rw [← hD]
    ext p
    simp
  have hlaw : (cond free D).map E = cond free₀ D₀ := by
    have h := map_shiftRows_conditioned_bridgeLaw hR hlr l hl hr (n + 1)
      x y standardWienerPathLaw D
    change (cond free D).map E = cond free₀ (E.symm ⁻¹' D) at h
    rwa [hD₀] at h
  -- The accepted cut transport preserves the free mass at the sampled pins.
  have hA (p : Fin (n + 1) → C(Icc l r, ℝ)) : A p = A₀ (E p) := by
    have h := ch_gap_shift_cut_acceptance hst₀ hst l hl hr hs ht n f p
      (inc₀ ⟨s - l, le_rfl, hst₀.le⟩) (inc₀ ⟨t - l, hst₀.le, le_rfl⟩)
      (inc ⟨s, le_rfl, hst.le⟩) (inc ⟨t, hst.le, le_rfl⟩) hs ht
    simpa only [hwCut, hwCut₀] using! h
  have htest : E ⁻¹' {p | A₀ p < q} = {p | A p < q} := by
    ext p
    exact Iff.of_eq (congrArg (fun a => a < q) (hA p).symm)
  -- Apply the zero-origin estimate and evaluate the conditioned pushforward.
  have hbound : 0 < free₀ D₀ → (cond free₀ D₀) {p | A₀ p < q} ≤ q / free₀ D₀ :=
    ch_bridge_subwindow_acceptance_low_tail hs₀ hst₀ ht₀ x y w₀ q
  have h := hbound (hmass.symm ▸ hpos)
  rwa [← hlaw, E.map_apply, htest, hmass] at h

private abbrev UnitPath := C(Icc (0 : ℝ) 1, ℝ)

private abbrev BridgeData (k : ℕ) :=
  ({d : ℝ // 0 < d} × ((Fin k → ℝ) × (Fin k → ℝ))) × UnitPath

-- The normalized free mass is the measurable section of the accepted proper event.
private noncomputable def unitAcceptance {k : ℕ} (p : BridgeData k) : ℝ≥0∞ :=
  rescaledMelonFreeBridgeKernel k p.1 (Prod.mk p ⁻¹' rescaledMelonProperBridgeEvent k)

private theorem measurable_unitAcceptance (k : ℕ) : Measurable (@unitAcceptance k) :=
  Kernel.measurable_kernel_prodMk_left
    (κ := (rescaledMelonFreeBridgeKernel k).comap Prod.fst measurable_fst)
    (measurableSet_rescaledMelonProperBridgeEvent k)

-- The projection makes the clock a continuous map for every exterior datum.
-- On a containing window both the projection and duration clamp are inactive.
private noncomputable def fixedCutClock (s t l r : ℝ) :
    C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  ⟨fun v => projIcc 0 1 zero_le_one ((s + (t - s) * v.1 - l) / max (t - s) (r - l)), by
    apply continuous_projIcc.comp
    fun_prop⟩

private theorem fixedCutClock_comp {l s t r : ℝ} (hls : l < s) (hst : s < t) (htr : t < r)
    (j : C(Icc s t, Icc l r)) (hj : ∀ u, (j u : ℝ) = u) :
    (bridgeUnitTime (hls.trans (hst.trans htr))).comp (fixedCutClock s t l r) =
      j.comp (bridgeUnitTime hst) := by
  have hd : 0 < r - l := sub_pos.mpr (hls.trans (hst.trans htr))
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  let u := bridgeUnitTime hst v
  change l + (r - l) * (projIcc 0 1 zero_le_one
    (((u : ℝ) - l) / max (t - s) (r - l)) : ℝ) = j u
  rw [hj, max_eq_right (by linarith : t - s ≤ r - l)]
  have hv : ((u : ℝ) - l) / (r - l) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hls.le.trans u.2.1)) hd.le,
      (div_le_iff₀ hd).2 (by linarith [u.2.2])⟩
  rw [projIcc_of_mem zero_le_one hv]
  change l + (r - l) * (((u : ℝ) - l) / (r - l)) = u
  field_simp [hd.ne']
  ring

-- The new span stays physical when the stopped paths are parametrized on [0,1].
private noncomputable def fixedCutData {k : ℕ} {s t : ℝ} (hst : s < t) (l r : ℝ)
    (w : UnitPath) (z : Fin k → UnitPath) : BridgeData k :=
  let c := fixedCutClock s t l r
  ((⟨t - s, sub_pos.mpr hst⟩,
    (fun i => z i (c ⟨0, by norm_num⟩), fun i => z i (c ⟨1, by norm_num⟩))), w.comp c)

private theorem measurable_fixedCutData {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {s t : ℝ}
    (hst : s < t) {l r : Ω → ℝ} {w : Ω → UnitPath} {z : Ω → Fin k → UnitPath}
    (hl : Measurable l) (hr : Measurable r) (hw : Measurable w) (hz : Measurable z) :
    Measurable (fun X => fixedCutData hst (l X) (r X) (w X) (z X)) := by
  have hc (v : Icc (0 : ℝ) 1) : Measurable (fun X => fixedCutClock s t (l X) (r X) v) :=
    (continuous_projIcc (h := zero_le_one)).measurable.comp ((measurable_const.sub hl).div
      (measurable_const.max (hr.sub hl)))
  have hp (v : Icc (0 : ℝ) 1) :
      Measurable (fun X i => z X i (fixedCutClock s t (l X) (r X) v)) :=
    Measurable.of_eval fun i => continuous_eval.measurable.comp
      (((measurable_pi_apply i).comp hz).prodMk (hc v))
  exact (measurable_const.prodMk ((hp _).prodMk (hp _))).prodMk
    (ContinuousMap.measurable_iff_eval.mpr fun v =>
      continuous_eval.measurable.comp (hw.prodMk (hc v)))

private noncomputable def fixedAcceptance {n : ℕ} {s t : ℝ} (hst : s < t)
    (w : C(Icc s t, ℝ)) (z : Fin (n + 1) → C(Icc s t, ℝ)) : ℝ≥0∞ :=
  (Measure.pi fun i => (brownianBridgeLaw hst
    (z i ⟨s, le_rfl, hst.le⟩) (z i ⟨t, hst.le, le_rfl⟩) standardWienerPathLaw :
      Measure C(Icc s t, ℝ)))
    {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, w u < p 0 u}

-- Identify the wall composition and both cut evaluations before comparing masses.
private theorem fixedCutData_acceptance {n : ℕ} {l s t r : ℝ}
    (hls : l < s) (hst : s < t) (htr : t < r)
    (w : C(Icc l r, ℝ)) (z : Fin (n + 1) → C(Icc l r, ℝ))
    (j : C(Icc s t, Icc l r)) (hj : ∀ u, (j u : ℝ) = u) :
    let h := hls.trans (hst.trans htr)
    unitAcceptance (fixedCutData hst l r (bridgeTimeChange h w)
      (fun i => bridgeTimeChange h (z i))) =
      fixedAcceptance hst (w.comp j) (fun i => (z i).comp j) := by
  intro h
  have hc := fixedCutClock_comp hls hst htr j hj
  have hl : bridgeUnitTime hst ⟨0, by norm_num⟩ = ⟨s, le_rfl, hst.le⟩ :=
    Subtype.ext (by simp [bridgeUnitTime])
  have hr : bridgeUnitTime hst ⟨1, by norm_num⟩ = ⟨t, hst.le, le_rfl⟩ :=
    Subtype.ext (by simp [bridgeUnitTime])
  have hwall : (bridgeTimeChange h w).comp (fixedCutClock s t l r) =
      bridgeTimeChange hst (w.comp j) := by
    simp only [bridgeTimeChange, ContinuousMap.comp_assoc, hc]
  have hrow (i : Fin (n + 1)) :
      (bridgeTimeChange h (z i)).comp (fixedCutClock s t l r) =
        bridgeTimeChange hst ((z i).comp j) := by
    simp only [bridgeTimeChange, ContinuousMap.comp_assoc, hc]
  have hx (i : Fin (n + 1)) := congrArg (fun f : UnitPath => f ⟨0, by norm_num⟩) (hrow i)
  have hy (i : Fin (n + 1)) := congrArg (fun f : UnitPath => f ⟨1, by norm_num⟩) (hrow i)
  simp only [ContinuousMap.comp_apply, bridgeTimeChange, hl, hr] at hx hy
  simp only [fixedCutData, unitAcceptance, fixedAcceptance, hwall]
  have hm := ch_inner_physical_acceptance_mass hst (w.comp j)
    (fun i => z i (j ⟨s, le_rfl, hst.le⟩)) (fun i => z i (j ⟨t, hst.le, le_rfl⟩))
  simp only [ContinuousMap.comp_apply, bridgeTimeChange] at hm ⊢
  simpa only [hx, hy, forall_and] using! hm.symm

/-- Corwin–Hammond Proposition 3.5 (5)–(6) for the actual finite Brownian melons,
with the deterministic window `[-T,T]` fixed before the error tolerance.
The tolerance-dependent window from `rescaledMelon_stopped_central_estimates`
is used for resampling. The cutoff is common to acceptance and the compact gap. -/
theorem rescaledMelon_actual_fixed_subwindow_acceptance_and_gap
    (n : ℕ) (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ hL : T + 2 ≤ L, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, ∃ hk : n + 1 < (m + 1) + 1,
        let U : ℝ := -(L : ℝ) - 1
        let V : ℝ := (L : ℝ) + 3
        let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow U V)
        let hI : -T < T := by linarith
        let sub : Icc (-T) T ⊆ Icc U V := Icc_subset_Icc (by linarith) (by linarith)
        let inc : C(Icc (-T) T, Icc U V) := ⟨inclusion sub, continuous_inclusion sub⟩
        let rows := fun (X : Fin (m + 2) → C(Icc U V, ℝ)) i =>
          (X (rescaledMelonTopRow hk.le i).1).comp inc
        let wall := fun (X : Fin (m + 2) → C(Icc U V, ℝ)) =>
          (X (rescaledMelonLowerRow hk).1).comp inc
        let low := {X | (Measure.pi fun i => (brownianBridgeLaw hI
          (rows X i ⟨-T, le_rfl, hI.le⟩) (rows X i ⟨T, hI.le, le_rfl⟩)
          standardWienerPathLaw : Measure C(Icc (-T) T, ℝ)))
          {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, wall X u < p 0 u} < ENNReal.ofReal δ}
        let gap := rows ⁻¹' chStrictSmallGap n δ
        (MeasurableSet low ∧ P.real low < ε) ∧ (MeasurableSet gap ∧ P.real gap < ε) := by
  -- Choose the stopped comparison window and its cutoff for one third of the budget.
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, hL, M, _, γ, hγ, hcentral⟩ :=
    rescaledMelon_stopped_central_estimates n T η hT hη
  let δ := min γ (γ * η)
  have hδ : 0 < δ := lt_min hγ (mul_pos hγ hη)
  refine ⟨L, hL, δ, hδ, ?_⟩
  filter_upwards [hcentral, (tendsto_add_atTop_nat 1).eventually
    (rescaledMelonTime_eventually_pos_at (-(L : ℝ) - 1))] with m hm hclock
  obtain ⟨hk, hcentral⟩ := hm
  refine ⟨hk, ?_⟩
  intro U V P hI sub inc rows wall low gap
  let Ω := Fin (m + 2) → C(Icc U V, ℝ)
  let S := Fin (n + 1) → UnitPath
  let B := (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × UnitPath
  have hU : U < -(T + 2) := by dsimp [U]; linarith
  have hV : T + 2 < V := by dsimp [V]; linarith
  let l (X : Ω) := chGuardedSupportLeft hT hk hU.le hV.le M X + 1
  let r (X : Ω) := chGuardedSupportRight hT hk hU.le hV.le M X - 1
  have hg (X : Ω) : U < l X ∧ l X < r X ∧ r X < V :=
    (chGuardedSupport_guards hT hk hU hV M X).2
  have hls (X : Ω) : l X < -T := by
    have h : chGuardedSupportLeft hT hk hU.le hV.le M X ≤ -(T + 2) + 1 / 2 :=
      min_le_right _ _
    dsimp [l]
    linarith
  have htr (X : Ω) : T < r X := by
    have h : T + 2 - 1 / 2 ≤ chGuardedSupportRight hT hk hU.le hV.le M X :=
      le_max_right _ _
    dsimp [r]
    linarith
  have hstop (a b : ℝ) (_ : U < a) (_ : a < b) (_ : b < V) :
      MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock (m + 1) (n + 1)) U V a b)
        inferInstance] {X | l X ≤ a ∧ b ≤ r X} :=
    chGuardedSupport_stopping_domain hT hk hU.le hV.le M 1 a b
  let mStop := rescaledMelonStoppingExterior
    (rescaledMelonTopBlock (m + 1) (n + 1)) U V l r hstop
  let : MeasurableSpace Ω := MeasurableSpace.pi
  let p (X : Ω) : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ V} :=
    ⟨(l X, r X), (hg X).1.le, (hg X).2.1, (hg X).2.2.le⟩
  let p' (X : Ω) : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ V} :=
    ⟨(l X, r X), (hg X).1.le, (hg X).2.1.le, (hg X).2.2.le⟩
  let incJ (X : Ω) : C(Icc (l X) (r X), Icc U V) :=
    ⟨inclusion (Icc_subset_Icc (hg X).1.le (hg X).2.2.le), continuous_inclusion _⟩
  let j (X : Ω) : C(Icc (-T) T, Icc (l X) (r X)) :=
    ⟨inclusion (Icc_subset_Icc (hls X).le (htr X).le), continuous_inclusion _⟩
  let rowsJ (X : Ω) (i : Fin (n + 1)) := (X (rescaledMelonTopRow hk.le i).1).comp (incJ X)
  let wallJ (X : Ω) := (X (rescaledMelonLowerRow hk).1).comp (incJ X)
  let x (X : Ω) (i : Fin (n + 1)) := rowsJ X i ⟨l X, le_rfl, (hg X).2.1.le⟩
  let y (X : Ω) (i : Fin (n + 1)) := rowsJ X i ⟨r X, (hg X).2.1.le, le_rfl⟩
  let w (X : Ω) := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).1) (p' X)
  let Y (X : Ω) : S := fun i => rescaledMelonAffineReadout
    (X (rescaledMelonTopRow hk.le i).1) (p' X)
  let O (X : Ω) : B := ((l X, r X), (x X, y X), w X)
  let free (X : Ω) := Measure.pi fun i => (brownianBridgeLaw (hg X).2.1
    (x X i) (y X i) standardWienerPathLaw : Measure C(Icc (l X) (r X), ℝ))
  let D (X : Ω) := {z : Fin (n + 1) → C(Icc (l X) (r X), ℝ) |
    (∀ u, StrictMono (fun i => z i u)) ∧ ∀ u, wallJ X u < z 0 u}
  obtain ⟨κ, hO, hmStop, _, hκ, _, hjoint⟩ :=
    rescaledMelon_stopping_gibbs_boundary_joint_test hk.le (by omega) hclock l r hg hk hstop
  change Measurable[mStop] O at hO
  -- The good exterior is exactly the complement of low acceptance on the shifted window.
  let data (X : Ω) : BridgeData (n + 1) :=
    ((⟨r X - l X, sub_pos.mpr (hg X).2.1⟩, (x X, y X)), w X)
  have hdata : Measurable[mStop] data :=
    ((Measurable.subtype_mk (hO.fst.snd.sub hO.fst.fst)).prodMk hO.snd.fst).prodMk hO.snd.snd
  let E : Set Ω := {X | ENNReal.ofReal γ ≤ unitAcceptance (data X)}
  have hE : MeasurableSet[mStop] E :=
    measurableSet_le measurable_const ((measurable_unitAcceptance _).comp hdata)
  have hE' : MeasurableSet E := hmStop _ hE
  have hmass (X : Ω) : free X (D X) = unitAcceptance (data X) := by
    simpa only [forall_and] using! ch_inner_physical_acceptance_mass (hg X).2.1
      (wallJ X) (x X) (y X)
  have hbad : Eᶜ = chGuardedInnerLowAcceptance hT hk hU hV M γ := by
    ext X
    change (¬ ENNReal.ofReal γ ≤ unitAcceptance (data X)) ↔ _
    rw [not_le, ← hmass X]
    simp only [chGuardedInnerLowAcceptance, chInnerLowAcceptance, mem_ofPred_eq, forall_and]
    rfl
  -- Build the Borel joint test from the fixed-duration bridge data.
  let test : Set (B × S) := {z |
    unitAcceptance (fixedCutData hI z.1.1.1 z.1.1.2 z.1.2.2 z.2) < ENNReal.ofReal δ}
  have htest : MeasurableSet test := measurableSet_lt ((measurable_unitAcceptance _).comp
    (measurable_fixedCutData hI measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_fst.snd.snd measurable_snd)) measurable_const
  have hsample : (fun X => (O X, Y X)) ⁻¹' test = low := by
    ext X
    exact Iff.of_eq (congrArg (fun a => a < ENNReal.ofReal δ)
      (fixedCutData_acceptance (hls X) hI (htr X) (wallJ X) (rowsJ X) (j X) (fun _ => rfl)))
  have hsample_meas : Measurable (fun X => (O X, Y X)) :=
    (hO.mono hmStop le_rfl).prodMk
      (rescaledMelonStoppingInterior_readout_measurable hk.le U V l r hg hstop)
  -- Transfer each good stopped fiber to the physical law and use the cut estimate.
  have hfiber (X : Ω) (hX : X ∈ E) :
      κ X (Prod.mk (O X) ⁻¹' test) ≤ ENNReal.ofReal η := by
    let read := fun (z : Fin (n + 1) → C(Icc (l X) (r X), ℝ)) i =>
      bridgeTimeChange (hg X).2.1 (z i)
    let avoid : Set S := {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
    have hread : Measurable read := Measurable.of_eval fun i =>
      (continuous_bridgeTimeChange (hg X).2.1).measurable.comp (measurable_pi_apply i)
    have hsec : MeasurableSet (Prod.mk (O X) ⁻¹' test) :=
      htest.preimage (measurable_const.prodMk measurable_id)
    have hav : read ⁻¹' avoid = D X := by
      simpa only [forall_and] using!
        ch_inner_physical_preimage (hg X).2.1 (wallJ X) (x X) (y X)
    have hx : (fun i => Y X i ⟨0, by norm_num⟩) = x X := by
      simp only [Y, x, p', rowsJ, incJ, rescaledMelonAffineReadout, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, inclusion, mul_zero, add_zero]
    have hy : (fun i => Y X i ⟨1, by norm_num⟩) = y X := by
      simp only [Y, y, p', rowsJ, incJ, rescaledMelonAffineReadout, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, inclusion, mul_one, show l X + (r X - l X) = r X by ring]
    let pinned (a b : Fin (n + 1) → ℝ) := Measure.pi fun i =>
      (brownianBridgeLaw (hg X).2.1 (a i) (b i) standardWienerPathLaw :
        Measure C(Icc (l X) (r X), ℝ))
    have hlaw : κ X = (cond (pinned (fun i => Y X i ⟨0, by norm_num⟩)
        (fun i => Y X i ⟨1, by norm_num⟩)) (read ⁻¹' avoid)).map read :=
      (hκ X).trans (stopped_melon_bridge_fiber_eq_physical hk X (p X))
    rw [hx, hy, hav] at hlaw
    change κ X = (cond (free X) (D X)).map read at hlaw
    have hpre : read ⁻¹' (Prod.mk (O X) ⁻¹' test) = {z |
        fixedAcceptance hI ((wallJ X).comp (j X)) (fun i => (z i).comp (j X)) <
          ENNReal.ofReal δ} := by
      ext z
      exact Iff.of_eq (congrArg (fun a => a < ENNReal.ofReal δ)
        (fixedCutData_acceptance (hls X) hI (htr X) (wallJ X) z (j X) (fun _ => rfl)))
    have hγle : ENNReal.ofReal γ ≤ free X (D X) := (hmass X).symm ▸ hX
    have hpos : 0 < free X (D X) := (ENNReal.ofReal_pos.mpr hγ).trans_le hγle
    have hbound : (cond (free X) (D X)) {z |
        fixedAcceptance hI ((wallJ X).comp (j X)) (fun i => (z i).comp (j X)) <
          ENNReal.ofReal δ} ≤ ENNReal.ofReal δ / free X (D X) :=
      ch_bridge_subwindow_acceptance_low_tail_physical (hls X) hI (htr X)
        (x X) (y X) (wallJ X) (ENNReal.ofReal δ) hpos
    rw [hlaw, Measure.map_apply hread hsec, hpre]
    apply hbound.trans
    refine (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl (measure_ne_top _ _))).2 ?_
    calc
      ENNReal.ofReal δ ≤ ENNReal.ofReal (η * γ) := by
        rw [mul_comm η γ]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal η * ENNReal.ofReal γ := ENNReal.ofReal_mul hη.le
      _ ≤ ENNReal.ofReal η * free X (D X) := mul_le_mul_right hγle _
  -- The stopped Gibbs test integrates the good-fiber bound with the exterior indicator.
  let F := test.indicator (1 : B × S → ℝ)
  have hF (z : B × S) : ‖F z‖ ≤ 1 := by
    by_cases hz : z ∈ test <;> simp [F, hz]
  obtain ⟨_, _, hpred, hint⟩ := (hjoint E hE).2 F (measurable_const.indicator htest) 1 hF
  change IntegrableOn (fun X => ∫ z, F (O X, z) ∂κ X) E P at hpred
  change (∫ X in E, F (O X, Y X) ∂P) = ∫ X in E, ∫ z, F (O X, z) ∂κ X ∂P at hint
  have hlowm : MeasurableSet low := hsample ▸ htest.preimage hsample_meas
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  have hgood : P.real (low ∩ E) ≤ η := by
    have hleft : (∫ X in E, F (O X, Y X) ∂P) = P.real (low ∩ E) :=
      hsample ▸ (integral_indicator_one (htest.preimage hsample_meas)).trans
        (measureReal_restrict_apply (htest.preimage hsample_meas))
    have hle (X : Ω) (hX : X ∈ E) : (∫ z, F (O X, z) ∂κ X) ≤ η := by
      have hsec := htest.preimage (measurable_const.prodMk (measurable_id (α := S)) :
        Measurable (Prod.mk (O X)))
      change ∫ z, (Prod.mk (O X) ⁻¹' test).indicator (1 : S → ℝ) z ∂κ X ≤ η
      rw [integral_indicator_one hsec]
      exact ENNReal.toReal_le_of_le_ofReal hη.le (hfiber X hX)
    rw [← hleft, hint]
    refine (setIntegral_mono_on hpred (integrable_const η) hE' hle).trans ?_
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_left hη.le measureReal_le_one
  -- Add the bad exterior budget.
  have hlarge : P.real Eᶜ < η := hbad ▸ hcentral.1.2
  have hlow : P.real low < ε := calc
    P.real low ≤ P.real ((low ∩ E) ∪ Eᶜ) := measureReal_mono (subset_inter_union_compl_right low E)
    _ ≤ P.real (low ∩ E) + P.real Eᶜ := measureReal_union_le _ _
    _ < ε := by dsimp [η] at hgood hlarge; linarith
  -- The accepted central estimate already bounds the gap on the fixed core.
  have hgapm : MeasurableSet gap := (measurableSet_chStrictSmallGap n δ).preimage <|
    Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval (inc u)).comp (measurable_pi_apply _)
  have hsubGap : gap ⊆ rows ⁻¹' chStrictSmallGap n γ := by
    rintro X ⟨i, u, hu⟩
    exact ⟨i, u, hu.trans_le (min_le_left _ _)⟩
  have hgap : P.real gap < ε :=
    ((measureReal_mono hsubGap).trans_lt hcentral.2.2.2).trans (by dsimp [η]; linarith)
  exact ⟨⟨hlowm, hlow⟩, hgapm, hgap⟩

end PathLaws.DL
