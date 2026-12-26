module

public import PathLaws.LastPassage.BrownianAvoidingBridgeNormalizedLaw
public import PathLaws.LastPassage.CHBridgeMaximumReflection

/-! # Two-wall bridge continuity

The fixed-window continuity argument used in Corwin–Hammond Proposition 3.7
uses centered proposals, strict two-wall clearance, and bounded test integrals. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- A centered bridge with deterministic drift cannot touch an upper wall while
remaining below it. This transfers `centered_bridge_drift_no_touch` using
`ch_centered_bridge_negation`, for Corwin–Hammond Proposition 3.7. -/
theorem ae_centered_bridge_upper_drift_no_touch (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (f : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath),
      ¬ ((∀ u, 0 ≤ f u - c * brownianBridgePath hT 0 0 w u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u - c * brownianBridgePath hT 0 0 w u = 0) := by
  let W : Measure NonnegativePath := standardWienerPathLaw
  let B := brownianBridgePath hT 0 0
  let μ : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  have hn : ∀ᵐ w ∂W, ¬ ((∀ u, 0 ≤ f u + c * B w u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        f u + c * B w u = 0) := by
    apply ae_iff.mpr
    simpa only [W, B, not_not] using centered_bridge_drift_no_touch T hT f c hc
  -- Push the scalar no-touch property to the centered bridge law.
  have hB : MeasurePreserving B W μ := ⟨measurable_brownianBridgePath hT 0 0, rfl⟩
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  have hg (u : Set.Icc (0 : ℝ) (T : ℝ)) :
      0 < g u ↔ 0 < (u : ℝ) ∧ (u : ℝ) < T := by
    change 0 < 2 * min (u : ℝ) ((T : ℝ) - u) / T ↔ _
    rw [div_pos_iff_of_pos_right hT, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      lt_min_iff, sub_pos]
  have hmeas : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ¬ ((∀ u, 0 ≤ f u + c * p u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f u + c * p u = 0)} := by
    have hm := (measurableSet_nonnegative_touch_path g).preimage
      (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => f + c • p) by fun_prop)
    apply MeasurableSet.compl (s := {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | (∀ u, 0 ≤ f u + c * p u) ∧ ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧ f u + c * p u = 0})
    simpa only [Set.preimage_ofPred_eq, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hg, and_assoc] using hm
  have hμ : ∀ᵐ p ∂μ, ¬ ((∀ u, 0 ≤ f u + c * p u) ∧
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
        f u + c * p u = 0) := by
    rw [← hB.map_eq, ae_map_iff hB.measurable.aemeasurable hmeas]
    exact hn
  -- Negation preserves that law; pull the property back to Wiener paths.
  have hneg : MeasurePreserving (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => -p) μ μ :=
    ⟨by fun_prop, ch_centered_bridge_negation T hT⟩
  have hp := hB.quasiMeasurePreserving.ae (hneg.quasiMeasurePreserving.ae hμ)
  filter_upwards [hp] with w hw
  simpa only [ContinuousMap.neg_apply, mul_neg, sub_eq_add_neg] using hw

/-- Under strictly separated endpoints, each upper gap is either positive
throughout or negative somewhere. This combines
`ae_centered_bridge_upper_drift_no_touch` with `normalized_window_gap_dichotomy`
for the continuity argument in Corwin–Hammond Proposition 3.7. -/
theorem ae_normalizedBridge_upper_gaps_dichotomy {n : ℕ} (x y : Fin n → ℝ)
    (upper : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) (hc : 0 < c)
    (hx : ∀ i, x i < upper ⟨0, by norm_num⟩)
    (hy : ∀ i, y i < upper ⟨1, by norm_num⟩) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i, (∀ u, normalizedBridgePath (x i) (y i) c (w i) u < upper u) ∨
        ∃ u, upper u < normalizedBridgePath (x i) (y i) c (w i) u := by
  let T : ℝ≥0 := ⟨1, by norm_num⟩
  have hT : (0 : ℝ) < T := by change (0 : ℝ) < 1; norm_num
  let a (i : Fin n) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u => x i + (y i - x i) * (u : ℝ), by fun_prop⟩
  let f (i : Fin n) : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := upper - a i
  have hn : ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)), ∀ i, ¬
      ((∀ u, 0 ≤ f i u - c * brownianBridgePath hT 0 0 (w i) u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ), 0 < (u : ℝ) ∧ (u : ℝ) < T ∧
          f i u - c * brownianBridgePath hT 0 0 (w i) u = 0) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae
      (ae_centered_bridge_upper_drift_no_touch T hT (f i) c hc)
  have hz : ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)), ∀ i, w i 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)) i).quasiMeasurePreserving.ae
      standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  -- Pull scalar no-touch to each coordinate and use the endpoint margins.
  filter_upwards [hn, hz] with w hw hw0
  intro i
  let g := upper - normalizedBridgePath (x i) (y i) c (w i)
  have h0 : 0 < g ⟨0, by norm_num⟩ := by
    change 0 < upper _ - normalizedBridgePath (x i) (y i) c (w i) _
    rw [normalizedBridgePath_start _ _ _ _ (hw0 i)]
    exact sub_pos.mpr (hx i)
  have h1 : 0 < g ⟨1, by norm_num⟩ := by
    change 0 < upper _ - normalizedBridgePath (x i) (y i) c (w i) _
    rw [normalizedBridgePath_end]
    exact sub_pos.mpr (hy i)
  have hcontact : ¬ ((∀ u, 0 ≤ g u) ∧ ∃ u : Set.Icc (0 : ℝ) 1,
      0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ g u = 0) := by
    have he (u : Set.Icc (0 : ℝ) 1) :
        f i u - c * brownianBridgePath hT 0 0 (w i) u = g u := by
      change (upper u - (x i + (y i - x i) * (u : ℝ))) -
        c * brownianBridgePath hT 0 0 (w i) u =
        upper u - (x i + (y i - x i) * (u : ℝ) +
          c * brownianBridgePath hT 0 0 (w i) u)
      ring
    rintro ⟨ha, u, hu0, hu1, hu⟩
    apply hw i
    exact ⟨fun t => (he t).symm ▸ ha t, u, hu0, hu1, by rw [he]; exact hu⟩
  simpa only [g, ContinuousMap.sub_apply, sub_pos, sub_neg] using
    normalized_window_gap_dichotomy g h0 h1 hcontact

/-- The strict two-wall and row-order event is eventually unchanged under
uniform wall and endpoint convergence. This combines
`ae_normalizedBridge_avoiding_eventually` and
`ae_normalizedBridge_upper_gaps_dichotomy` for Proposition 3.7. -/
theorem ae_normalizedBridge_twoWall_eventually {n : ℕ} {ι : Type*} (l : Filter ι)
    (x y : Fin n → ℝ) (lo hi : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ)
    (xs ys : ι → Fin n → ℝ) (ls us : ι → C(Set.Icc (0 : ℝ) 1, ℝ)) (cs : ι → ℝ)
    (hx : Filter.Tendsto xs l (nhds x)) (hy : Filter.Tendsto ys l (nhds y))
    (hl : Filter.Tendsto ls l (nhds lo)) (hu : Filter.Tendsto us l (nhds hi))
    (hc : Filter.Tendsto cs l (nhds c)) (hcpos : 0 < c)
    (hxo : StrictMono x) (hyo : StrictMono y)
    (hxl : ∀ i, lo ⟨0, by norm_num⟩ < x i)
    (hyl : ∀ i, lo ⟨1, by norm_num⟩ < y i)
    (hxu : ∀ i, x i < hi ⟨0, by norm_num⟩)
    (hyu : ∀ i, y i < hi ⟨1, by norm_num⟩) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ᶠ k in l,
        (((∀ i u, ls k u < normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u) ∧
          ∀ u i j, i < j → normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u <
            normalizedBridgePath (xs k j) (ys k j) (cs k) (w j) u) ∧
          ∀ i u, normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u < us k u) ↔
        (((∀ i u, lo u < normalizedBridgePath (x i) (y i) c (w i) u) ∧
          ∀ u i j, i < j → normalizedBridgePath (x i) (y i) c (w i) u <
            normalizedBridgePath (x j) (y j) c (w j) u) ∧
          ∀ i u, normalizedBridgePath (x i) (y i) c (w i) u < hi u) := by
  filter_upwards [ae_normalizedBridge_avoiding_eventually l x y lo c xs ys ls cs
    hx hy hl hc hcpos hxo hyo hxl hyl,
    ae_normalizedBridge_upper_gaps_dichotomy x y hi c hcpos hxu hyu] with w hw hg
  have hp (i : Fin n) : Filter.Tendsto
      (fun k => normalizedBridgePath (xs k i) (ys k i) (cs k) (w i)) l
      (nhds (normalizedBridgePath (x i) (y i) c (w i))) :=
    tendsto_normalizedBridgePath l (fun k => xs k i) (fun k => ys k i) cs
      (x i) (y i) c (w i) ((continuous_apply i).continuousAt.tendsto.comp hx)
      ((continuous_apply i).continuousAt.tendsto.comp hy) hc
  -- The finite family of upper gaps has stable strict sign.
  have hupper : ∀ᶠ k in l, ∀ i,
      (∀ u, normalizedBridgePath (xs k i) (ys k i) (cs k) (w i) u < us k u) ↔
      (∀ u, normalizedBridgePath (x i) (y i) c (w i) u < hi u) := by
    apply Filter.eventually_all.mpr
    intro i
    have hd : (∀ u, 0 < (hi - normalizedBridgePath (x i) (y i) c (w i)) u) ∨
        ∃ u, (hi - normalizedBridgePath (x i) (y i) c (w i)) u < 0 := by
      simpa only [ContinuousMap.sub_apply, sub_pos, sub_neg] using hg i
    have he := normalized_window_gap_eventually l _
      (fun k => us k - normalizedBridgePath (xs k i) (ys k i) (cs k) (w i))
      (hu.sub (hp i)) hd
    simpa only [ContinuousMap.sub_apply, sub_pos] using he
  filter_upwards [hw, hupper] with k hk hkupper
  constructor <;> rintro ⟨hbase, hup⟩ <;> constructor
  · exact hk.mp hbase
  · intro i; exact (hkupper i).mp (hup i)
  · exact hk.mpr hbase
  · intro i; exact (hkupper i).mpr (hup i)

/-- Strict clearance of both walls and strict row order is measurable, by
`measurableSet_normalizedBridge_avoiding` and compactness of the time window
(Corwin–Hammond Proposition 3.7). -/
theorem measurableSet_normalizedBridge_twoWall {n : ℕ}
    (lo hi : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ((∀ i u, lo u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)) ∧
        ∀ i u, X i u < hi u} := by
  have hu (i : Fin n) : MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ∀ u, X i u < hi u} := by
    have ho : IsOpen {g : C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ u, 0 < g u} := by
      simpa [Set.range_subset_iff] using
        (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) 1)
          (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
    have hm : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) => hi - X i) := by
      fun_prop
    simpa only [Set.preimage_ofPred_eq, ContinuousMap.sub_apply, sub_pos] using
      ho.measurableSet.preimage hm
  have hupper : MeasurableSet {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ i u, X i u < hi u} := by
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, Set.ofPred_forall] using MeasurableSet.iInter hu
  exact (measurableSet_normalizedBridge_avoiding lo).inter hupper

/-- Bounded continuous two-wall test numerators converge in the common
proposal coupling, by `ae_normalizedBridge_twoWall_eventually` and dominated
convergence (Corwin–Hammond Proposition 3.7). -/
theorem tendsto_normalizedBridge_twoWall_numerator {n : ℕ}
    (x y : Fin n → ℝ) (lo hi : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (ls us : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hl : Filter.Tendsto ls Filter.atTop (nhds lo))
    (hu : Filter.Tendsto us Filter.atTop (nhds hi))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (hxl : ∀ i, lo ⟨0, by norm_num⟩ < x i)
    (hyl : ∀ i, lo ⟨1, by norm_num⟩ < y i)
    (hxu : ∀ i, x i < hi ⟨0, by norm_num⟩)
    (hyu : ∀ i, y i < hi ⟨1, by norm_num⟩)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let A := fun b d : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ((∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)) ∧
          ∀ i u, X i u < d u}
    let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
      normalizedBridgePath (a i) (b i) s (w i)
    (∀ k, Integrable (fun w => (A (ls k) (us k)).indicator test (R (xs k) (ys k) (cs k) w)) μ) ∧
    Integrable (fun w => (A lo hi).indicator test (R x y c w)) μ ∧
    Filter.Tendsto (fun k => ∫ w, (A (ls k) (us k)).indicator test (R (xs k) (ys k) (cs k) w) ∂μ)
      Filter.atTop (nhds (∫ w, (A lo hi).indicator test (R x y c w) ∂μ)) := by
  classical
  intro μ A R
  let F := fun k w => (A (ls k) (us k)).indicator test (R (xs k) (ys k) (cs k) w)
  let G := fun w => (A lo hi).indicator test (R x y c w)
  have hm (a b : Fin n → ℝ) (s : ℝ) : Measurable (R a b s) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (a i) (b i) s).comp (measurable_pi_apply i)
  have hmeas (b d : C(Set.Icc (0 : ℝ) 1, ℝ)) (a z : Fin n → ℝ) (s : ℝ) :
      Measurable (fun w => (A b d).indicator test (R a z s w)) :=
    (htest.measurable.indicator (measurableSet_normalizedBridge_twoWall b d)).comp (hm a z s)
  have hbound (b d : C(Set.Icc (0 : ℝ) 1, ℝ)) (a z : Fin n → ℝ) (s : ℝ) (w) :
      ‖(A b d).indicator test (R a z s w)‖ ≤ M := by
    by_cases h : R a z s w ∈ A b d
    · simpa [h] using hM (R a z s w)
    · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (R a z s w))
      simpa [h] using hM0
  have hi' (k) : Integrable (F k) μ := Integrable.of_bound
    (hmeas (ls k) (us k) (xs k) (ys k) (cs k)).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound (ls k) (us k) (xs k) (ys k) (cs k)))
  have hg : Integrable G μ := Integrable.of_bound
    (hmeas lo hi x y c).aestronglyMeasurable M
    (Filter.Eventually.of_forall (hbound lo hi x y c))
  refine ⟨hi', hg, ?_⟩
  -- The varying indicators agree eventually and the row paths converge uniformly.
  have hlim : ∀ᵐ w ∂μ, Filter.Tendsto (fun k => F k w) Filter.atTop (nhds (G w)) := by
    filter_upwards [ae_normalizedBridge_twoWall_eventually Filter.atTop x y lo hi c
      xs ys ls us cs hx hy hl hu hc hcpos hxo hyo hxl hyl hxu hyu] with w hw
    have hr : Filter.Tendsto (fun k => R (xs k) (ys k) (cs k) w) Filter.atTop
        (nhds (R x y c w)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_normalizedBridgePath Filter.atTop (fun k => xs k i) (fun k => ys k i)
        cs (x i) (y i) c (w i) ((continuous_apply i).continuousAt.tendsto.comp hx)
        ((continuous_apply i).continuousAt.tendsto.comp hy) hc
    have hw' : ∀ᶠ k in Filter.atTop,
        R (xs k) (ys k) (cs k) w ∈ A (ls k) (us k) ↔ R x y c w ∈ A lo hi := by
      filter_upwards [hw] with k hk
      exact hk
    by_cases h : R x y c w ∈ A lo hi
    · have he : ∀ᶠ k in Filter.atTop, F k w = test (R (xs k) (ys k) (cs k) w) := by
        filter_upwards [hw'] with k hk
        have h' := hk.mpr h
        simp [F, h']
      have hg' : G w = test (R x y c w) := by simp [G, h]
      rw [hg']
      exact (htest.continuousAt.tendsto.comp hr).congr' (he.mono fun _ e => e.symm)
    · have he : ∀ᶠ k in Filter.atTop, F k w = 0 := by
        filter_upwards [hw'] with k hk
        have h' : R (xs k) (ys k) (cs k) w ∉ A (ls k) (us k) := fun hh => h (hk.mp hh)
        simp [F, h']
      have hg' : G w = 0 := by simp [G, h]
      rw [hg']
      exact tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
  -- The fixed bound is integrable under the product probability measure.
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Filter.Eventually.of_forall fun k => (hi' k).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall
      (hbound (ls k) (us k) (xs k) (ys k) (cs k))
  · exact integrable_const M
  · exact hlim

/-- The unit-scale common proposal has the actual free bridge product law,
by `map_normalizedBridge_product` and the bridge sampler formula
(Corwin–Hammond Proposition 3.7). -/
theorem map_normalizedBridge_unit_product {n : ℕ} (x y : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))).map
      (fun w i => normalizedBridgePath (x i) (y i) 1 (w i)) =
    Measure.pi (fun i => (brownianBridgeLaw (by norm_num : (0 : ℝ) < 1) (x i) (y i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) 1, ℝ))) := by
  rw [map_normalizedBridge_product]
  congr 1
  funext i
  change (standardWienerPathLaw : Measure NonnegativePath).map _ =
    (standardWienerPathLaw : Measure NonnegativePath).map (brownianBridgePath _ _ _)
  congr 1
  funext w
  ext u
  simp [normalizedBridgePath, brownianBridgePath]
  ring

/-- Coupled two-wall indicators are integrals over the restriction of the
free bridge product, by `normalizedBridge_indicator_integrals`, `map_normalizedBridge_unit_product` and
`integral_indicator` (Corwin–Hammond Proposition 3.7). -/
theorem normalizedBridge_twoWall_indicator_integrals {n : ℕ} (x y : Fin n → ℝ)
    (lo hi : C(Set.Icc (0 : ℝ) 1, ℝ))
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let R := fun (w : Fin n → NonnegativePath) i => normalizedBridgePath (x i) (y i) 1 (w i)
    let Q := Measure.pi (fun i => (brownianBridgeLaw (by norm_num : (0 : ℝ) < 1) (x i) (y i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) 1, ℝ)))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ((∀ i u, lo u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)) ∧ ∀ i u, X i u < hi u}
    Integrable test (Q.restrict A) ∧
    (∫ w, A.indicator test (R w) ∂μ) = ∫ X in A, test X ∂Q := by
  intro μ R Q A
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (x i) (y i) 1).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_normalizedBridge_twoWall lo hi
  have hQ : μ.map R = Q := map_normalizedBridge_unit_product x y
  -- Two-wall restriction is dominated by the accepted lower-wall restriction.
  have hlower := (normalizedBridge_indicator_integrals x y 1 lo test htest M hM).2.1
  have hsub : A ⊆ {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, lo u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)} := fun _ h => h.1
  have hi : Integrable test (Q.restrict A) := by
    rw [← hQ]
    exact hlower.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨hi, ?_⟩
  -- Change variables under the coupled product and restrict to the event.
  rw [← hQ, ← integral_map_of_stronglyMeasurable hR
    (htest.stronglyMeasurable.indicator hA), integral_indicator hA]

private theorem normalized_restriction_formula {E : Type*} [MeasurableSpace E]
    (Q : Measure E) (A : Set E) (f : E → ℝ)
    (hf : Integrable f (Q.restrict A)) :
    Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
    (∫ X, f X ∂((Q A)⁻¹ • Q.restrict A)) =
      (∫ X in A, f X ∂Q) / (Q A).toReal := by
  by_cases hp : Q A = 0
  · rw [Measure.restrict_eq_zero.mpr hp]
    simp [hp, integrable_zero_measure]
  · refine ⟨hf.smul_measure (ENNReal.inv_ne_top.mpr hp), ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The strict two-wall acceptance masses of the free bridge products converge,
and their normalized restrictions converge on every bounded continuous test
when the limiting acceptance mass is positive. Integrability holds for each
restriction and each normalized restriction. This is the
fixed-window continuity step of Corwin–Hammond Proposition 3.7; positivity at
an observed block is a separate support argument. The proof uses
`tendsto_normalizedBridge_twoWall_numerator` and
`normalizedBridge_twoWall_indicator_integrals`. -/
theorem tendsto_twoWall_bridge_mass_and_expectation {n : ℕ}
    (x y : Fin n → ℝ) (lo hi : C(Set.Icc (0 : ℝ) 1, ℝ))
    (xs ys : ℕ → Fin n → ℝ) (ls us : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hl : Filter.Tendsto ls Filter.atTop (nhds lo))
    (hu : Filter.Tendsto us Filter.atTop (nhds hi))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (hxl : ∀ i, lo ⟨0, by norm_num⟩ < x i)
    (hyl : ∀ i, lo ⟨1, by norm_num⟩ < y i)
    (hxu : ∀ i, x i < hi ⟨0, by norm_num⟩)
    (hyu : ∀ i, y i < hi ⟨1, by norm_num⟩)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let A := fun b d : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        ((∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)) ∧
          ∀ i u, X i u < d u}
    let Q := fun a b : Fin n → ℝ => Measure.pi (fun i =>
      (brownianBridgeLaw (by norm_num : (0 : ℝ) < 1) (a i) (b i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) 1, ℝ)))
    (∀ k, Integrable test ((Q (xs k) (ys k)).restrict (A (ls k) (us k)))) ∧
    Integrable test ((Q x y).restrict (A lo hi)) ∧
    Filter.Tendsto (fun k => ((Q (xs k) (ys k)) (A (ls k) (us k))).toReal)
      Filter.atTop (nhds (((Q x y) (A lo hi)).toReal)) ∧
    (∀ k, Integrable test (((Q (xs k) (ys k)) (A (ls k) (us k)))⁻¹ •
      (Q (xs k) (ys k)).restrict (A (ls k) (us k)))) ∧
    (0 < (Q x y) (A lo hi) →
      Integrable test (((Q x y) (A lo hi))⁻¹ • (Q x y).restrict (A lo hi)) ∧
      (∀ᶠ k in Filter.atTop,
        0 < (Q (xs k) (ys k)) (A (ls k) (us k)) ∧
        Integrable test (((Q (xs k) (ys k)) (A (ls k) (us k)))⁻¹ •
          (Q (xs k) (ys k)).restrict (A (ls k) (us k)))) ∧
      Filter.Tendsto (fun k => ∫ X, test X ∂(((Q (xs k) (ys k)) (A (ls k) (us k)))⁻¹ •
        (Q (xs k) (ys k)).restrict (A (ls k) (us k)))) Filter.atTop
        (nhds (∫ X, test X ∂(((Q x y) (A lo hi))⁻¹ • (Q x y).restrict (A lo hi))))) := by
  intro A Q
  let μ : Measure (Fin n → NonnegativePath) :=
    Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
  let R := fun (a b : Fin n → ℝ) (w : Fin n → NonnegativePath) i =>
    normalizedBridgePath (a i) (b i) 1 (w i)
  have hi' (a b : Fin n → ℝ) (v z : C(Set.Icc (0 : ℝ) 1, ℝ))
      (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
      (hf : Continuous f) (B : ℝ) (hB : ∀ X, ‖f X‖ ≤ B) :
      Integrable f ((Q a b).restrict (A v z)) ∧
      (∫ w, (A v z).indicator f (R a b w) ∂μ) =
        ∫ X in A v z, f X ∂(Q a b) :=
    normalizedBridge_twoWall_indicator_integrals a b v z f hf B hB
  have ht (k) := hi' (xs k) (ys k) (ls k) (us k) test htest M hM
  have ht0 := hi' x y lo hi test htest M hM
  have h1 (k) := hi' (xs k) (ys k) (ls k) (us k) (fun _ => 1) continuous_const 1 (by simp)
  have h10 := hi' x y lo hi (fun _ => 1) continuous_const 1 (by simp)
  -- Transfer both dominated-convergence limits to the free product restrictions.
  have hn := (tendsto_normalizedBridge_twoWall_numerator x y lo hi 1 xs ys ls us
    (fun _ => 1) hx hy hl hu tendsto_const_nhds one_pos hxo hyo hxl hyl hxu hyu
    test htest M hM).2.2
  have hd := (tendsto_normalizedBridge_twoWall_numerator x y lo hi 1 xs ys ls us
    (fun _ => 1) hx hy hl hu tendsto_const_nhds one_pos hxo hyo hxl hyl hxu hyu
    (fun _ => 1) continuous_const 1 (by simp)).2.2
  change Filter.Tendsto (fun k => ∫ w, (A (ls k) (us k)).indicator test (R (xs k) (ys k) w) ∂μ)
    Filter.atTop (nhds (∫ w, (A lo hi).indicator test (R x y w) ∂μ)) at hn
  change Filter.Tendsto (fun k => ∫ w, (A (ls k) (us k)).indicator (fun _ => (1 : ℝ))
    (R (xs k) (ys k) w) ∂μ) Filter.atTop
    (nhds (∫ w, (A lo hi).indicator (fun _ => (1 : ℝ)) (R x y w) ∂μ)) at hd
  simp only [(ht _).2, ht0.2] at hn
  simp only [(h1 _).2, h10.2, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hd
  refine ⟨fun k => (ht k).1, ht0.1, hd, ?_, ?_⟩
  · intro k
    exact (normalized_restriction_formula (Q (xs k) (ys k)) (A (ls k) (us k))
      test (ht k).1).1
  intro hp
  have hfinite : (Q x y) (A lo hi) ≠ ⊤ := measure_ne_top _ _
  have hp' : 0 < ((Q x y) (A lo hi)).toReal := ENNReal.toReal_pos hp.ne' hfinite
  have hevent : ∀ᶠ k in Filter.atTop, 0 < ((Q (xs k) (ys k)) (A (ls k) (us k))).toReal :=
    hd.eventually (eventually_gt_nhds hp')
  have hpos : ∀ᶠ k in Filter.atTop, 0 < (Q (xs k) (ys k)) (A (ls k) (us k)) := by
    filter_upwards [hevent] with k hk
    exact (ENNReal.toReal_pos_iff.mp hk).1.bot_lt
  -- The normalized integral is the quotient, including at zero mass.
  have hnorm (a b : Fin n → ℝ) (v z : C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    normalized_restriction_formula (Q a b) (A v z) test (hi' a b v z test htest M hM).1
  refine ⟨(hnorm x y lo hi).1, ?_, ?_⟩
  · filter_upwards [hpos] with k hk
    exact ⟨hk, (hnorm (xs k) (ys k) (ls k) (us k)).1⟩
  · rw [(hnorm x y lo hi).2]
    have hdiv := hn.div hd (ne_of_gt hp')
    apply hdiv.congr'
    filter_upwards [] with k
    exact (hnorm (xs k) (ys k) (ls k) (us k)).2.symm

end PathLaws.DL
