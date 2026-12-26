module

public import PathLaws.Provider.KS.HalfLineGrid.TiltedPolymerQdefAux
import GreensCDRP.Frozen.Polymer.P2PExistsUnique
import GreensCDRP.Frozen.Polymer.M2MExistsUniqueWithFiniteDimLaw
import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set

private theorem eq_of_isTiltedPolymer (z : NormalizedGreenFunction) (θ t x : ℝ) (ht : 0 < t)
    (hD : Integrable (tiltedPartitionWeight z θ t x ht))
    (hDpos : 0 < tiltedPartition z θ t x ht hD) (R Q : PathLaw 0 t)
    (hR : IsTiltedPolymer z θ t x ht hD hDpos R)
    (hQ : IsTiltedPolymer z θ t x ht hD hDpos Q) :
    R = Q := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Icc (0 : ℝ) t)) dense_univ
  intro F
  obtain ⟨n, τ, hτ, hleft, hright, hcover⟩ :=
    exists_sorted_path_grid 0 t ht (F.image fun r => r.1)
  obtain ⟨_, _, _, hRm, _⟩ := hR.2 n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  obtain ⟨_, _, _, hQm, _⟩ := hQ.2 n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  have hprefix : pathMarginal R (fun i : Fin (n + 1) => τ i.castSucc) =
      pathMarginal Q (fun i : Fin (n + 1) => τ i.castSucc) := hRm.trans hQm.symm
  let pad (q : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.snoc q x
  have hpad : Measurable pad :=
    (continuous_id.finSnoc (A := fun _ : Fin (n + 2) => ℝ)
      (continuous_const (y := x))).measurable
  have hprefixMeas : Measurable (pathGrid (fun i : Fin (n + 1) => τ i.castSucc)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  -- The omitted coordinate is almost surely the same pin for both laws.
  have hfull (L : PathLaw 0 t) (hL : ∀ᵐ Y ∂L.toMeasure, Y ⟨t, ht.le, le_rfl⟩ = x) :
      pathMarginal L τ =
        (pathMarginal L (fun i : Fin (n + 1) => τ i.castSucc)).map pad := by
    unfold pathMarginal
    rw [Measure.map_map hpad hprefixMeas]
    apply Measure.map_congr
    filter_upwards [hL] with Y hY
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [pathGrid, hright, pad, Function.comp_apply, Fin.snoc_last] using hY
    · simp only [pathGrid, pad, Function.comp_apply, Fin.snoc_castSucc]
  have hm := (hfull R hR.1).trans
    ((congrArg (Measure.map pad) hprefix).trans (hfull Q hQ.1).symm)
  -- Project the sorted grid back to the requested finite set of observations.
  have hex (r : F) : ∃ i, τ i = r.1.1 :=
    hcover _ (Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩)
  choose ι hι using hex
  let proj (q : Fin (n + 2) → ℝ) (r : F) := q (ι r)
  have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
  have hgrid : Measurable (pathGrid τ) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have heq := congrArg (Measure.map proj) hm
  unfold pathMarginal at heq
  rw [Measure.map_map hproj hgrid, Measure.map_map hproj hgrid] at heq
  simpa only [proj, pathGrid, Function.comp_def, hι] using heq

private theorem physicalGreen_pos_of_p2p (z : NormalizedGreenFunction)
    (s y t x : ℝ) (h : s < t) (Q : PathLaw s t) (hQ : IsP2PPolymer z 1 s y t x h Q) :
    0 < physicalGreen z t x s y h := by
  let a : Icc s t := ⟨s, le_rfl, h.le⟩
  let b : Icc s t := ⟨t, h.le, le_rfl⟩
  let τ : Fin (0 + 2) → Icc s t := ![a, b]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact h
  obtain ⟨hpos, _, _⟩ := hQ 0 τ hτ rfl rfl
  exact segment_green_pos z 1 s y t x h hpos

/-- The well-defined endpoint-pinned law in Dunlap–Sørensen, `eq:Qdef`
and KS-E38, is the CDRP measure-to-measure polymer with the exponential
start density and a terminal Dirac mass. -/
theorem tiltedPolymer_qdef_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
      ∃ Q : (θ t : ℝ) → 0 < t → ℝ → E → PathLaw 0 t,
        (∀ θ t ht x, Measurable (Q θ t ht x)) ∧
        ∀ (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ),
          ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
          ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
            IsTiltedPolymer (Z ω) θ t x ht hD hDpos (Q θ t ht x ω) ∧
            ∀ R : PathLaw 0 t, IsTiltedPolymer (Z ω) θ t x ht hD hDpos R →
              R = Q θ t ht x ω := by
  classical
  -- Both CDRP existence theorems hold on a common event before parameters are chosen.
  have hp2p := existsUnique_p2pPolymer_ae Ω P W hW Z hZ
  have hm2m := existsUnique_m2mPolymer_with_finiteDimLaw_ae Ω P W hW Z hZ
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hp2p.and hm2m))
  let E := Nᶜ
  have hE : ∀ᵐ ω ∂P, ω ∈ E := ae_iff.mpr (by simpa [E] using hN0)
  have hcommon (ω : E) := not_not.mp (fun hn => ω.2 (hsub hn))
  have hpoint (ω : E) (s y t x : ℝ) (h : s < t) :=
    (hcommon ω).1 s y t x 1 h
  let point (ω : E) (s t : ℝ) (h : s < t) (y x : ℝ) : PathLaw s t :=
    (hpoint ω s y t x h).exists.choose
  have hpointLaw (ω : E) (s t : ℝ) (h : s < t) (y x : ℝ) :
      IsP2PPolymer (Z ω) 1 s y t x h (point ω s t h y x) :=
    (hpoint ω s y t x h).exists.choose_spec
  -- Specialize the endpoint mixture to inverse temperature one and the tilted pair.
  have hmix (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ) :=
    (hcommon ω).2 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
      (exponential_dirac_mem_icmm θ x) (point ω 0 t ht) (hpointLaw ω 0 t ht)
  let Q (θ t : ℝ) (ht : 0 < t) (x : ℝ) (ω : E) : PathLaw 0 t := (hmix ω θ t ht x).choose
  have hgrid (θ t : ℝ) (ht : 0 < t) (x : ℝ) (ω : E) := (hmix ω θ t ht x).choose_spec.2.2
  -- The finite positive mixture partition gives the Bochner denominator at every endpoint.
  have hpartition (ω : E) (θ t : ℝ) (ht : 0 < t) (x : ℝ) :=
    tiltedPartition_of_m2m (Z ω) θ t x ht
      (fun y => (physicalGreen_pos_of_p2p (Z ω) 0 y t x ht
        (point ω 0 t ht y x) (hpointLaw ω 0 t ht y x)).le)
      (hmix ω θ t ht x).choose_spec.1.2.2.1
      (hmix ω θ t ht x).choose_spec.1.2.2.2.1
  refine ⟨E, hN.compl, hE, Q, ?_, ?_⟩
  · intro θ t ht x
    exact measurable_tiltedPolymer_of_m2m (Z ∘ Subtype.val) (hZ.1.comp measurable_subtype_coe)
      θ t x ht (Q θ t ht x) (hgrid θ t ht x)
  · intro ω θ t ht x
    let hD (u : ℝ) (hu : 0 < u) (y : ℝ) := (hpartition ω θ u hu y).choose
    have hDpos := (hpartition ω θ t ht x).choose_spec.1
    have hQ := isTiltedPolymer_of_m2m (Z ω) θ t x ht (Q θ t ht x ω)
      hD hDpos (hpartition ω θ t ht x).choose_spec.2 (hgrid θ t ht x ω)
    exact ⟨hD t ht x, hDpos, hQ, fun R hR => eq_of_isTiltedPolymer (Z ω) θ t x ht
      (hD t ht x) hDpos R (Q θ t ht x ω) hR hQ⟩

end PathLaws.KS

end
