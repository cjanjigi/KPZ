module

public import PathLaws.LastPassage.CHExteriorCentralActualTilt
public import PathLaws.LastPassage.CHCentralMinimumGapFiber

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped ENNReal NNReal

namespace PathLaws.DL

/-- The section estimate underlying the deterministic-witness transfer: if a
measurable middle event is tested at low section mass, that event’s
part has unnormalized mass at most the cutoff. It is the new free-exterior
section calculation used in the arbitrary-cut fixed-witness transfer built
on Corwin–Hammond Lemma 5.15. -/
theorem ch_product_section_low_tail
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : Set (Ω × X)) (hG : MeasurableSet G) (q : ℝ≥0∞) :
    (μ.prod ν) (G ∩ {p | ν (Prod.mk p.1 ⁻¹' G) < q}) ≤ q := by
  let a : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' G)
  have ha : Measurable a := measurable_measure_prodMk_left hG
  have hE : MeasurableSet {p : Ω × X | a p.1 < q} :=
    measurableSet_lt (ha.comp measurable_fst) measurable_const
  rw [Measure.prod_apply (hG.inter hE)]
  calc
    (∫⁻ ω, ν (Prod.mk ω ⁻¹' (G ∩ {p | a p.1 < q})) ∂μ) ≤
        ∫⁻ _ω, q ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : a ω < q
      · have he : Prod.mk ω ⁻¹' (G ∩ {p | a p.1 < q}) = Prod.mk ω ⁻¹' G := by
          ext z
          simp [h]
        rw [he]
        exact h.le
      · have he : Prod.mk ω ⁻¹' (G ∩ {p | a p.1 < q}) = ∅ := by
          ext z
          simp [h]
        simp [he]
    _ = q := by simp

private theorem measurableSet_continuous_wall_avoidance {s t : ℝ} (n : ℕ)
    (w : C(Icc s t, ℝ)) :
    MeasurableSet {p : Fin (n + 1) → C(Icc s t, ℝ) |
      (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, w u < p 0 u} := by
  have hc : IsClosed {q : (Fin (n + 1) → C(Icc s t, ℝ)) × Icc s t |
      q.1 0 q.2 ≤ w q.2} := by
    apply isClosed_le _ (w.continuous.comp continuous_snd)
    exact continuous_eval.comp (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd)
  have hp : IsClosed {p : Fin (n + 1) → C(Icc s t, ℝ) | ∃ u, p 0 u ≤ w u} := by
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p, u, hu, rfl⟩
    · rintro ⟨v, u, hu, rfl⟩
      exact ⟨u, hu⟩
  have hw : MeasurableSet {p : Fin (n + 1) → C(Icc s t, ℝ) | ∀ u, w u < p 0 u} := by
    convert hp.measurableSet.compl using 1
    ext p
    simp only [Set.mem_compl_iff, mem_ofPred_eq, not_exists, not_le]
  exact PathLaws.measurableSet_ordered_paths.inter hw

/-- The checked arbitrary-cut extension of Corwin–Hammond Lemma 5.15 gives the
new section estimate for the deterministic-witness transfer. It integrates
over the free exterior marginal and divides by the whole-window mass `W D`;
the printed lemma itself treats the unit-inset exterior tilt. -/
theorem ch_bridge_subwindow_acceptance_low_tail
    {n : ℕ} {s t R : ℝ} (hs : 0 < s) (hst : s < t) (htR : t < R)
    (x y : Fin (n + 1) → ℝ) (w : C(Icc (0 : ℝ) R, ℝ)) (q : ℝ≥0∞) :
    let hR := hs.trans (hst.trans htR)
    let W := Measure.pi fun i =>
      (brownianBridgeLaw hR (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) R, ℝ))
    let D := {p : Fin (n + 1) → C(Icc (0 : ℝ) R, ℝ) |
      (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, w u < p 0 u}
    let inc : Icc s t → Icc (0 : ℝ) R := fun u =>
      ⟨u, hs.le.trans u.2.1, u.2.2.trans htR.le⟩
    let a := fun p : Fin (n + 1) → C(Icc (0 : ℝ) R, ℝ) =>
      (Measure.pi fun i =>
        (brownianBridgeLaw hst
          (p i (inc ⟨s, le_rfl, hst.le⟩))
          (p i (inc ⟨t, hst.le, le_rfl⟩)) standardWienerPathLaw :
            Measure C(Icc s t, ℝ)))
        {z | (∀ u, StrictMono (fun i => z i u)) ∧
          ∀ u, w (inc u) < z 0 u}
    0 < W D → (cond W D) {p | a p < q} ≤ q / W D := by
  classical
  intro hR W D inc a _hpos
  let F := chExteriorCentralObserve (n := n) hs hst htR
  let ν := Measure.pi fun _ : Fin (n + 1) =>
    (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc s t, ℝ))
  let μ := W.map (fun p => (F p).1)
  let wall : C(Icc s t, ℝ) := w.comp (ContinuousMap.inclusion (Icc_subset_Icc hs.le htR.le))
  let H : Set (Fin (n + 1) → C(Icc s t, ℝ)) :=
    {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u, wall u < p 0 u}
  let reconstruct := chCentralReconstructed (n := n) hs hst htR
  let G := reconstruct ⁻¹' H
  have hF : Measurable F := (ch_brownian_bridge_vector_exterior_central_split_law hs hst htR x y).1
  have hsplit : W.map F = μ.prod ν :=
    (ch_brownian_bridge_vector_exterior_central_split_law hs hst htR x y).2
  -- The physical middle paths are measurable functions of the split coordinates.
  have hrec : Measurable reconstruct := by
    apply Measurable.of_eval
    intro i
    have hl : Measurable (fun z : CHExteriorCentralCoordinates n s t R =>
        (z.1 i).1 ⟨s, hs.le, le_rfl⟩) :=
      (ContinuousMap.measurable_eval _).comp
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
    have hr : Measurable (fun z : CHExteriorCentralCoordinates n s t R =>
        (z.1 i).2 ⟨t, le_rfl, htR.le⟩) :=
      (ContinuousMap.measurable_eval _).comp
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
    exact ((measurable_pi_apply i).comp measurable_snd).add
      ((continuous_brownianBridgePath_joint_provider hst).measurable.comp
        ((hl.prodMk hr).prodMk measurable_const))
  have hG : MeasurableSet G := (measurableSet_continuous_wall_avoidance n wall).preimage hrec
  -- Chord translation identifies each residual section with its pinned acceptance.
  have hsection (e) : ν (Prod.mk e ⁻¹' G) =
      (Measure.pi fun i => (brownianBridgeLaw hst ((e i).1 ⟨s, hs.le, le_rfl⟩)
        ((e i).2 ⟨t, le_rfl, htR.le⟩) standardWienerPathLaw : Measure C(Icc s t, ℝ))) H := by
    exact ch_central_section_mass hs hst htR n (fun u => wall u) e
  have hmass (p) : ν (Prod.mk (F p).1 ⁻¹' G) = a p := by
    rw [hsection]
    simp [a, H, wall, inc, F, chExteriorCentralObserve, ContinuousMap.inclusion, Set.inclusion]
  have ha : Measurable (fun p => a p) := by
    have hh := (measurable_measure_prodMk_left (ν := ν) hG).comp (measurable_fst.comp hF)
    convert hh using 1
    funext p
    exact (hmass p).symm
  have hE : MeasurableSet {p | a p < q} := measurableSet_lt ha measurable_const
  -- Whole-window avoidance implies middle avoidance under reconstruction.
  have hsub : D ∩ {p | a p < q} ⊆ F ⁻¹' (G ∩ {z | ν (Prod.mk z.1 ⁻¹' G) < q}) := by
    intro p hp
    constructor
    · have hh := ch_full_avoidance_eq_strips_inter_middle hs hst htR n (fun u => w u)
      have hm := (Set.ext_iff.mp hh p).2 hp.1
      exact hm.2
    · change ν (Prod.mk (F p).1 ⁻¹' G) < q
      rw [hmass]
      exact hp.2
  have hmeas : MeasurableSet (G ∩ {z | ν (Prod.mk z.1 ⁻¹' G) < q}) :=
    hG.inter (measurableSet_lt ((measurable_measure_prodMk_left hG).comp measurable_fst) measurable_const)
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure ν := inferInstance
  -- Transfer the product bound through the split and normalize the numerator.
  have hn : W (D ∩ {p | a p < q}) ≤ q := by
    calc
      _ ≤ W (F ⁻¹' (G ∩ {z | ν (Prod.mk z.1 ⁻¹' G) < q})) := measure_mono hsub
      _ = (μ.prod ν) (G ∩ {z | ν (Prod.mk z.1 ⁻¹' G) < q}) := by
        rw [← hsplit, Measure.map_apply hF hmeas]
      _ ≤ q := ch_product_section_low_tail μ ν G hG q
  rw [cond_apply' hE]
  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_left hn ((W D)⁻¹)

end PathLaws.DL
