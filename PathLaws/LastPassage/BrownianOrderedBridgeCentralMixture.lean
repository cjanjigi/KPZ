module

public import PathLaws.LastPassage.BrownianOrderedBridgeReversal
public import PathLaws.LastPassage.AiryBridgeRepresentationLaw
public import PathLaws.LastPassage.BrownianChamberDoob

/-! # Central restrictions of ordered Brownian bridges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

def centralClock {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), Icc (0 : ℝ) (T : ℝ)) :=
  ⟨fun u => ⟨(s : ℝ) + u, by
    constructor
    · exact add_nonneg s.coe_nonneg u.2.1
    · have hu := u.2.2
      have hsub : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst
      have hu' : (u : ℝ) ≤ (t : ℝ) - s := hsub ▸ hu
      have hupper : (s : ℝ) + u ≤ (t : ℝ) := by linarith [hu']
      exact hupper.trans (by exact_mod_cast htT)⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

/-- The translated central restriction uses the physical clock on `[0,t-s]`. -/
def centralBridgeRestriction {n : ℕ} {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Fin n → C(Icc (0 : ℝ) ((t - s : ℝ≥0) : ℝ), ℝ) :=
  fun i => (X i).comp (centralClock hst htT)

/-- The central restriction map is continuous, by `ContinuousMap.continuous_precomp`. -/
theorem continuous_centralBridgeRestriction {n : ℕ} {T s t : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) :
    Continuous (centralBridgeRestriction (n := n) hst htT) := by
  apply continuous_pi
  intro i
  change Continuous (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X i).comp _)
  exact (ContinuousMap.continuous_precomp (Z := ℝ) (centralClock hst htT)).comp
    ((continuous_apply i) : Continuous (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => X i))

/-- The inverse affine clock on a positive physical interval. -/
noncomputable def inverseBridgeClock (q : ℝ≥0) (hq : (0 : ℝ) < q) :
    C(Icc (0 : ℝ) (q : ℝ), Icc (0 : ℝ) 1) :=
  ⟨fun u => (iccHomeoI 0 (q : ℝ) hq) u,
    (iccHomeoI 0 (q : ℝ) hq).continuous⟩

/-- The physical suffix law follows from `orderedBrownianBridgeKernel_cut_suffix`
by undoing its unit clock. -/
theorem orderedBrownianBridgeKernel_cut_physical_suffix {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y})
    (F : (Fin n → ℝ) × (Fin n → C(Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ), ℝ)) → ℝ≥0∞)
    (hF : Measurable F) :
    let hq : (0 : ℝ) < (T - s : ℝ≥0) := by
      exact_mod_cast tsub_pos_iff_lt.mpr hsT
    (∫⁻ X, F (fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩,
      centralBridgeRestriction hsT.le le_rfl X) ∂orderedBrownianBridgeKernel T hT x y) =
    ∫⁻ z : {z : Fin n → ℝ // StrictMono z},
      ∫⁻ X, F (z.1, X) ∂orderedBrownianBridgeKernel (T - s) hq z.1 y
      ∂(((volume.withDensity (fun z : Fin n → ℝ => ENNReal.ofReal
        (Matrix.det (fun i j => gaussianPDFReal (x i) s (z j)) *
          Matrix.det (fun i j => gaussianPDFReal (z i) (T - s) (y.1 j)) /
          Matrix.det (fun i j => gaussianPDFReal (x i) T (y.1 j))))).restrict
            {z | StrictMono z}).comap Subtype.val) := by
  intro hq
  -- Undo the unit parametrization inside the measurable test.
  let U := inverseBridgeClock (T - s) hq
  let G : (Fin n → ℝ) × (Fin n → C(Icc (0 : ℝ) 1, ℝ)) → ℝ≥0∞ :=
    fun p => F (p.1, fun i => (p.2 i).comp U)
  have hG : Measurable G := by
    apply hF.comp
    apply Measurable.prodMk measurable_fst
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.continuous_precomp (Z := ℝ) U).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)
  -- The original suffix returns to the translated physical restriction.
  have houter (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      (fun i => (BrownianBridgeGibbs.bridgeTimeChange (show (s : ℝ) < T from hsT)
        (BrownianBridgeGibbs.bridgeSuffix (c := s) (X i))).comp U) =
        centralBridgeRestriction hsT.le le_rfl X := by
    funext i
    apply ContinuousMap.ext
    intro u
    simp only [BrownianBridgeGibbs.bridgeTimeChange, BrownianBridgeGibbs.bridgeSuffix,
      centralBridgeRestriction, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1
    apply Subtype.ext
    simp only [BrownianBridgeGibbs.bridgeUnitTime, centralClock,
      ContinuousMap.coe_mk, U, inverseBridgeClock,
      NNReal.coe_sub hsT.le, iccHomeoI_apply_coe]
    field_simp [ne_of_gt (sub_pos.mpr (show (s : ℝ) < T from hsT))]
    ring
  -- The shortened kernel path returns to its original physical clock.
  have hinner (X : Fin n → C(Icc (0 : ℝ) ((T - s : ℝ≥0) : ℝ), ℝ)) :
      (fun i => (BrownianBridgeGibbs.bridgeTimeChange hq (X i)).comp U) = X := by
    funext i
    apply ContinuousMap.ext
    intro u
    simp only [BrownianBridgeGibbs.bridgeTimeChange, ContinuousMap.comp_apply]
    congr 1
    apply Subtype.ext
    simp only [BrownianBridgeGibbs.bridgeUnitTime,
      ContinuousMap.coe_mk, U, inverseBridgeClock, iccHomeoI_apply_coe,
      sub_zero, zero_add]
    field_simp [ne_of_gt hq]
  -- Transfer the accepted cut identity through both clock identities.
  simpa only [G, houter, hinner] using
    orderedBrownianBridgeKernel_cut_suffix T s hT hs hsT x hx y G hG

local notation "BridgePaths[" n ", " T "]" => (Fin n → C(Icc (0 : ℝ) ((T : ℝ≥0) : ℝ), ℝ))

private def bridgeEval {n : ℕ} {T : ℝ≥0} (u : Icc (0 : ℝ) (T : ℝ))
    (X : BridgePaths[n, T]) : Fin n → ℝ := fun i => X i u

private theorem measurable_bridgeEval {n : ℕ} {T : ℝ≥0} (u : Icc (0 : ℝ) (T : ℝ)) :
    Measurable (bridgeEval (n := n) u) := .of_eval fun i =>
  (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)

private noncomputable def orderedBridgePinLaw {n : ℕ} {T : ℝ≥0}
    (hT : (0 : ℝ) < T) (x y : BrownianChamber n) (s : ℝ≥0) (hsT : s ≤ T) :
    Measure (BrownianChamber n) :=
  ((orderedBrownianBridgeKernel T hT x.1 y).map
    (bridgeEval ⟨s, s.coe_nonneg, hsT⟩)).comap Subtype.val

private theorem lintegral_orderedBridge_cut_suffix {n : ℕ} {T s : ℝ≥0}
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    (x y : BrownianChamber n) (hD : (0 : ℝ) < (T - s : ℝ≥0))
    (F : (Fin n → ℝ) × BridgePaths[n, T - s] → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (bridgeEval ⟨s, s.coe_nonneg, hsT.le⟩ X, centralBridgeRestriction hsT.le le_rfl X)
      ∂orderedBrownianBridgeKernel T hT x.1 y) =
    ∫⁻ z, ∫⁻ X, F (z.1, X) ∂orderedBrownianBridgeKernel (T - s) hD z.1 y
      ∂orderedBridgePinLaw hT x y s hsT.le := by
  -- Identify the determinant density in the physical cut with the pin's marginal law.
  unfold orderedBridgePinLaw bridgeEval
  rw [(orderedBrownianBridgeKernel_interior_density T s hT hs hsT x.1 x.2 y).1]
  exact orderedBrownianBridgeKernel_cut_physical_suffix T s hT hs hsT x.1 x.2 y F hF

private def reverseBridge {n : ℕ} (U : ℝ≥0) (X : BridgePaths[n, U]) :
    BridgePaths[n, U] := fun i => reverseIntervalPath 0 (U : ℝ) (X i)

private theorem measurable_reverseBridge {n : ℕ} (U : ℝ≥0) :
    Measurable (reverseBridge (n := n) U) := by
  apply Measurable.of_eval
  intro i
  apply (ContinuousMap.measurable_iff_eval.mpr ?_).comp (measurable_pi_apply i)
  intro u
  exact ContinuousMap.measurable_eval _

private theorem lintegral_orderedBridge_cut_prefix {n : ℕ} {U q d : ℝ≥0}
    (hU : (0 : ℝ) < U) (hq : (0 : ℝ) < q) (hqU : q < U)
    (hd : (0 : ℝ) < d) (hdU : d ≤ U) (hqd : U - q = d)
    (x y : BrownianChamber n)
    (F : (Fin n → ℝ) × BridgePaths[n, d] → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F (bridgeEval ⟨d, d.coe_nonneg, hdU⟩ X, fun i => prefixPath hdU (X i))
      ∂orderedBrownianBridgeKernel U hU x.1 y) =
    ∫⁻ w, ∫⁻ X, F (w.1, X) ∂orderedBrownianBridgeKernel d hd x.1 w
      ∂orderedBridgePinLaw hU y x q hqU.le := by
  subst d
  let G : (Fin n → ℝ) × BridgePaths[n, U - q] → ℝ≥0∞ :=
    fun p => F (p.1, reverseBridge (U - q) p.2)
  have hG : Measurable G :=
    hF.comp (measurable_fst.prodMk ((measurable_reverseBridge _).comp measurable_snd))
  let eval := bridgeEval (n := n) ⟨q, q.coe_nonneg, hqU.le⟩
  let suffix := centralBridgeRestriction (n := n) hqU.le le_rfl
  -- In the reversed path, the cut reads the right end of the original prefix.
  have hpin (X : BridgePaths[n, U]) :
      eval (reverseBridge U X) =
        bridgeEval ⟨((U - q : ℝ≥0) : ℝ), (U - q).coe_nonneg, NNReal.coe_le_coe.mpr hdU⟩ X := by
    funext i
    change X i ⟨0 + (U : ℝ) - q, _⟩ = X i ⟨(U - q : ℝ≥0), _⟩
    apply congrArg (X i)
    apply Subtype.ext
    change 0 + (U : ℝ) - q = ((U - q : ℝ≥0) : ℝ)
    rw [zero_add, NNReal.coe_sub hqU.le]
  -- Reversing the cut suffix evaluates the original path at U - (q + (U - q - u)).
  have hpath (X : BridgePaths[n, U]) :
      reverseBridge (U - q) (suffix (reverseBridge U X)) =
        fun i => prefixPath hdU (X i) := by
    funext i
    apply ContinuousMap.ext
    intro u
    simp only [suffix, reverseBridge, reverseIntervalPath, centralBridgeRestriction,
      centralClock, prefixPath, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    apply congrArg (X i)
    apply Subtype.ext
    simp only [NNReal.coe_sub hqU.le]
    ring
  have htest : Measurable (fun X => G (eval X, suffix X)) :=
    hG.comp ((measurable_bridgeEval _).prodMk
      (continuous_centralBridgeRestriction hqU.le le_rfl).measurable)
  calc
    _ = ∫⁻ X, G (eval (reverseBridge U X), suffix (reverseBridge U X))
        ∂orderedBrownianBridgeKernel U hU x.1 y := by
      apply lintegral_congr
      intro X
      change _ = F (eval (reverseBridge U X), reverseBridge (U - q) (suffix (reverseBridge U X)))
      rw [hpin, hpath]
    -- Transfer the test to the reversed full bridge, and cut it at q.
    _ = ∫⁻ X, G (eval X, suffix X) ∂orderedBrownianBridgeKernel U hU y.1 x := by
      have hmap : (orderedBrownianBridgeKernel U hU x.1 y).map (reverseBridge U) =
          orderedBrownianBridgeKernel U hU y.1 x :=
        map_orderedBrownianBridgeKernel_reverse U hU x.1 y.1 x.2 y.2
      rw [← hmap]
      exact (lintegral_map htest (measurable_reverseBridge U)).symm
    _ = ∫⁻ w, ∫⁻ X, G (w.1, X) ∂orderedBrownianBridgeKernel (U - q) hd w.1 x
        ∂orderedBridgePinLaw hU y x q hqU.le :=
      lintegral_orderedBridge_cut_suffix hU hq hqU y x hd G hG
    -- Reverse each cut suffix to obtain the actual bridge from x to w.
    _ = _ := by
      apply lintegral_congr
      intro w
      have hmap : (orderedBrownianBridgeKernel (U - q) hd w.1 x).map
          (reverseBridge (U - q)) = orderedBrownianBridgeKernel (U - q) hd x.1 w :=
        map_orderedBrownianBridgeKernel_reverse (U - q) hd w.1 x.1 w.2 x.2
      rw [← hmap]
      exact (lintegral_map (hF.comp measurable_prodMk_left) (measurable_reverseBridge _)).symm

private theorem lintegral_orderedBridge_two_cuts {n : ℕ} {T s t : ℝ≥0}
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < t) (htT : t < T)
    (x y : BrownianChamber n)
    (F : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgePaths[n, t - s] → ℝ≥0∞)
    (hF : Measurable F) :
    let hsT := hst.trans htT
    let hU := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hsT)
    let hqU := tsub_lt_tsub_left_of_le htT.le hst
    let hd := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)
    (∫⁻ X, F ((bridgeEval ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.le⟩ X,
        bridgeEval ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT.le⟩ X),
      centralBridgeRestriction hst.le htT.le X) ∂orderedBrownianBridgeKernel T hT x.1 y) =
    ∫⁻ z, ∫⁻ w, ∫⁻ X, F ((z.1, w.1), X) ∂orderedBrownianBridgeKernel (t - s) hd z.1 w
      ∂orderedBridgePinLaw hU y z (T - t) hqU.le ∂orderedBridgePinLaw hT x y s hsT.le := by
  intro hsT hU hqU hd
  have hq : (0 : ℝ) < (T - t : ℝ≥0) := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr htT)
  have hdU : t - s ≤ T - s := tsub_le_tsub_right htT.le s
  have hqd : T - s - (T - t) = t - s := tsub_tsub_tsub_cancel_left htT.le
  let eval := bridgeEval (n := n)
    ⟨((t - s : ℝ≥0) : ℝ), (t - s).coe_nonneg, NNReal.coe_le_coe.mpr hdU⟩
  let G : (Fin n → ℝ) × BridgePaths[n, T - s] → ℝ≥0∞ :=
    fun p => F ((p.1, eval p.2), fun i => prefixPath hdU (p.2 i))
  have hG : Measurable G := by
    apply hF.comp
    exact (measurable_fst.prodMk ((measurable_bridgeEval _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i =>
        (BrownianBridgeGibbs.measurable_prefixPath hdU).comp
          ((measurable_pi_apply i).comp measurable_snd))
  -- In the first suffix, time t-s reads the original path at t.
  have hpin (X : BridgePaths[n, T]) :
      eval (centralBridgeRestriction hsT.le le_rfl X) =
        bridgeEval ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT.le⟩ X := by
    funext i
    simp only [eval, bridgeEval, centralBridgeRestriction, ContinuousMap.comp_apply]
    apply congrArg (X i)
    apply Subtype.ext
    simp only [centralClock, ContinuousMap.coe_mk, NNReal.coe_sub hst.le]
    ring
  -- Restricting that suffix to its prefix keeps exactly the time interval s+u, 0 ≤ u ≤ t-s.
  have hpath (X : BridgePaths[n, T]) :
      (fun i => prefixPath hdU (centralBridgeRestriction hsT.le le_rfl X i)) =
        centralBridgeRestriction hst.le htT.le X := by
    funext i
    apply ContinuousMap.ext
    intro u
    simp only [prefixPath, centralBridgeRestriction, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply]
    rfl
  calc
    _ = ∫⁻ X, G (bridgeEval ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.le⟩ X,
        centralBridgeRestriction hsT.le le_rfl X) ∂orderedBrownianBridgeKernel T hT x.1 y := by
      apply lintegral_congr
      intro X
      change _ = F ((_, eval (centralBridgeRestriction hsT.le le_rfl X)),
        fun i => prefixPath hdU (centralBridgeRestriction hsT.le le_rfl X i))
      rw [hpin, hpath]
    -- First cut at s and keep the physical suffix.
    _ = ∫⁻ z, ∫⁻ X, G (z.1, X) ∂orderedBrownianBridgeKernel (T - s) hU z.1 y
        ∂orderedBridgePinLaw hT x y s hsT.le :=
      lintegral_orderedBridge_cut_suffix hT hs hsT x y hU G hG
    -- Use the prefix law inside each suffix, cutting from the right at T-t.
    _ = _ := by
      apply lintegral_congr
      intro z
      let H : (Fin n → ℝ) × BridgePaths[n, t - s] → ℝ≥0∞ :=
        fun p => F ((z.1, p.1), p.2)
      have hH : Measurable H :=
        hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      exact lintegral_orderedBridge_cut_prefix hU hq hqU hd hdU hqd z y H hH

/-- The joint evaluation at the two cuts, viewed on pairs of strict chambers using
the conull ordering in `ae_orderedBrownianBridgeKernel`. -/
noncomputable def orderedBridgeCentralPinLaw {n : ℕ} (T s t : ℝ≥0)
    (hT : (0 : ℝ) < T) (hst : s ≤ t) (htT : t ≤ T) (x y : BrownianChamber n) :
    Measure (BrownianChamber n × BrownianChamber n) :=
  ((orderedBrownianBridgeKernel T hT x.1 y).map (fun X =>
    ((fun i => X i ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr (hst.trans htT)⟩),
     (fun i => X i ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT⟩)))).comap
      (Prod.map Subtype.val Subtype.val)

private theorem measurableEmbedding_chamberPairCoe (n : ℕ) :
    MeasurableEmbedding (Prod.map (Subtype.val : BrownianChamber n → Fin n → ℝ)
      (Subtype.val : BrownianChamber n → Fin n → ℝ)) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n)).prodMap
    (MeasurableEmbedding.subtype_coe (measurableSet_brownian_chamber n))

/-- The inclusion of the two strict chambers takes the pin law to the ordinary
joint evaluation pushforward, by `ae_orderedBrownianBridgeKernel` and
`MeasurableEmbedding.map_comap`. -/
theorem map_orderedBridgeCentralPinLaw {n : ℕ} {T s t : ℝ≥0}
    (hT : (0 : ℝ) < T) (hst : s ≤ t) (htT : t ≤ T) (x y : BrownianChamber n) :
    (orderedBridgeCentralPinLaw T s t hT hst htT x y).map (Prod.map Subtype.val Subtype.val) =
    (orderedBrownianBridgeKernel T hT x.1 y).map (fun X =>
      ((fun i => X i ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr (hst.trans htT)⟩),
       (fun i => X i ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT⟩))) := by
  let e := Prod.map (Subtype.val : BrownianChamber n → Fin n → ℝ)
    (Subtype.val : BrownianChamber n → Fin n → ℝ)
  let E := fun X : BridgePaths[n, T] =>
    (bridgeEval ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr (hst.trans htT)⟩ X,
     bridgeEval ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT⟩ X)
  have he : MeasurableEmbedding e := measurableEmbedding_chamberPairCoe n
  have hE : Measurable E := (measurable_bridgeEval _).prodMk (measurable_bridgeEval _)
  -- The ambient pushforward is supported on the range of the chamber-pair embedding.
  change (((orderedBrownianBridgeKernel T hT x.1 y).map E).comap e).map e =
    (orderedBrownianBridgeKernel T hT x.1 y).map E
  rw [he.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (p := (· ∈ range e)) hE.aemeasurable he.measurableSet_range).2
  filter_upwards [ae_orderedBrownianBridgeKernel T hT x.1 y] with X hX
  exact ⟨(⟨(E X).1, hX.2.2 _⟩, ⟨(E X).2, hX.2.2 _⟩), rfl⟩

/-- The two observed pins have a probability law, by `ae_orderedBrownianBridgeKernel`
and `orderedBrownianBridgeKernel_isMarkov`. -/
theorem orderedBridgeCentralPinLaw_isProbabilityMeasure {n : ℕ} {T s t : ℝ≥0}
    (hT : (0 : ℝ) < T) (hst : s ≤ t) (htT : t ≤ T) (x y : BrownianChamber n) :
    IsProbabilityMeasure (orderedBridgeCentralPinLaw T s t hT hst htT x y) := by
  have := (orderedBrownianBridgeKernel_isMarkov T hT x.1 x.2).isProbabilityMeasure y
  have hprob : IsProbabilityMeasure ((orderedBridgeCentralPinLaw T s t hT hst htT x y).map
      (Prod.map Subtype.val Subtype.val)) := by
    rw [map_orderedBridgeCentralPinLaw]
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (measurableEmbedding_chamberPairCoe n).measurable.aemeasurable).mp hprob

private theorem lintegral_orderedBridgeCentralPinLaw {n : ℕ} {T s t : ℝ≥0}
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < t) (htT : t < T)
    (x y : BrownianChamber n)
    (g : BrownianChamber n × BrownianChamber n → ℝ≥0∞) (hg : Measurable g) :
    let hsT := hst.trans htT
    let hU := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hsT)
    let hqU := tsub_lt_tsub_left_of_le htT.le hst
    (∫⁻ p, g p ∂orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y) =
    ∫⁻ z, ∫⁻ w, g (z, w) ∂orderedBridgePinLaw hU y z (T - t) hqU.le
      ∂orderedBridgePinLaw hT x y s hsT.le := by
  intro hsT hU hqU
  let e := Prod.map (Subtype.val : BrownianChamber n → Fin n → ℝ)
    (Subtype.val : BrownianChamber n → Fin n → ℝ)
  have he : MeasurableEmbedding e := measurableEmbedding_chamberPairCoe n
  -- Extend the chamber test to the ambient pins for application of the two cuts.
  let G := Function.extend e g (fun _ => 0)
  have hG : Measurable G := he.measurable_extend hg measurable_const
  have hGe (p : BrownianChamber n × BrownianChamber n) : G (e p) = g p :=
    he.injective.extend_apply g (fun _ => 0) p
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgePaths[n, t - s] → ℝ≥0∞ := fun p => G p.1
  let hd : (0 : ℝ) < (t - s : ℝ≥0) := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)
  -- For a pin-only test the probability of the entire central path space is one.
  have hmass (z w : BrownianChamber n) :
      (∫⁻ X, F ((z.1, w.1), X) ∂orderedBrownianBridgeKernel (t - s) hd z.1 w) = g (z, w) := by
    have := (orderedBrownianBridgeKernel_isMarkov (t - s) hd z.1 z.2).isProbabilityMeasure w
    change (∫⁻ _, G (e (z, w)) ∂orderedBrownianBridgeKernel (t - s) hd z.1 w) = g (z, w)
    rw [lintegral_const, measure_univ, mul_one, hGe]
  let E := fun X : BridgePaths[n, T] =>
    (bridgeEval ⟨s, s.coe_nonneg, NNReal.coe_le_coe.mpr (hst.le.trans htT.le)⟩ X,
     bridgeEval ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr htT.le⟩ X)
  have hE : Measurable E := (measurable_bridgeEval _).prodMk (measurable_bridgeEval _)
  calc
    _ = ∫⁻ p, G (e p) ∂orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y :=
      lintegral_congr fun p => (hGe p).symm
    _ = ∫⁻ p, G p ∂(orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y).map e :=
      (he.lintegral_map G).symm
    _ = ∫⁻ X, G (E X) ∂orderedBrownianBridgeKernel T hT x.1 y := by
      have hmap : (orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y).map e =
          (orderedBrownianBridgeKernel T hT x.1 y).map E :=
        map_orderedBridgeCentralPinLaw hT hst.le htT.le x y
      rw [hmap, lintegral_map hG hE]
    _ = _ := by
      have hcuts := lintegral_orderedBridge_two_cuts hT hs hst htT x y F
        (hG.comp measurable_fst)
      simpa only [hmass] using hcuts

/-- A strict-pin helper for the weak-pin bridge in Dauvergne–Virág Definition 2.2.
The two physical suffix cuts and the intervening time reversal supply the Lean
derivation of this central restriction mixture; the pinned source does not state
this helper as a theorem. -/
theorem map_orderedBrownianBridgeKernel_centralRestriction {n : ℕ} {T s t : ℝ≥0}
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < t) (htT : t < T)
    (x y : BrownianChamber n) :
    let hd : (0 : ℝ) < (t - s : ℝ≥0) := NNReal.coe_pos.mpr (tsub_pos_iff_lt.mpr hst)
    (orderedBrownianBridgeKernel T hT x.1 y).map (centralBridgeRestriction hst.le htT.le) =
      (orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y).bind
        (fun p => orderedBrownianBridgeKernel (t - s) hd p.1.1 p.2) := by
  intro hd
  let K := fun p : BrownianChamber n × BrownianChamber n =>
    orderedBrownianBridgeKernel (t - s) hd p.1.1 p.2
  have hK : Measurable K :=
    LastPassage.AiryBridgeRepresentationLaw.measurable_orderedBrownianBridgeKernel_endpoints (t - s) hd
  apply Measure.ext_of_lintegral
  intro f hf
  -- Transfer the path test through the restriction and through the measure bind.
  change _ = ∫⁻ X, f X ∂(orderedBridgeCentralPinLaw T s t hT hst.le htT.le x y).bind K
  rw [lintegral_map hf (continuous_centralBridgeRestriction hst.le htT.le).measurable,
    Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]
  -- Integrating against the true joint pin law reproduces the two cut integrals.
  rw [lintegral_orderedBridgeCentralPinLaw hT hs hst htT x y
    (fun p => ∫⁻ X, f X ∂K p) ((Measure.measurable_lintegral hf).comp hK)]
  exact lintegral_orderedBridge_two_cuts hT hs hst htT x y
    (fun p => f p.2) (hf.comp measurable_snd)

end PathLaws.DL
