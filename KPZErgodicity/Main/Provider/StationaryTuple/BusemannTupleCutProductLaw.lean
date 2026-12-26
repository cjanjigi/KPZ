module

public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleTimeLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreenLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleCutLaw
public import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Main.Green.BusemannStateFutureIndependence
public import KPZErgodicity.Main.Green.BusemannStatePathFactor

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter

/-- The auxiliary cut factorization for `thm:inv-n`, recorded in KE57, follows
from `original_busemann_past_noise`: the common tuple domain makes every
profile a past-measurable readout, while the future Green readout is measurable
from the future noise. -/
theorem busemann_tuple_cut_product_law_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) (lam : Fin n → ℝ) (T : ℝ) :
    busemannTupleCutLaw P.1 Z B lam T =
      (busemannTupleTimeLaw P.1 B lam T).prod (tupleFutureGreenLaw P.1 Z T) := by
  classical
  have hbase := original_busemann_past_noise ι P W hW hrecall Z hZ B hB T
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hdom := original_busemann_tuple_domain_event ι P W hW hrecall Z hZ B hB lam
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨ω₀, hω₀⟩ := hdom.2.exists
  -- Build one joint past-measurable readout of all tuple coordinates.
  have hex : ∀ i : Fin n, ∃ F : HermiteSobolev.HDual → AppendixCExtension.State,
      Measurable[busemannPastSigma B T] F ∧
      ∀ ω (h : (fun x => Real.exp (B ω (lam i) .minus ((T, 0), (T, x)))) ∈ GreensCDRP.cicm ∧ Real.exp (B ω (lam i) .minus ((T, 0), (T, 0))) = 1), F ω = ⟨⟨fun x => Real.exp (B ω (lam i) .minus ((T, 0), (T, x))), h.1⟩, h.2⟩ :=
    fun i => exists_measurable_busemann_past_state B T (lam i) (busemannTupleState lam ⟨B ω₀, hω₀⟩ T i)
  choose F hF hFval using hex
  let I : HermiteSobolev.HDual → Fin n → AppendixCExtension.State := fun ω i => F i ω
  have hIp : Measurable[busemannPastSigma B T] I := by
    let : MeasurableSpace HermiteSobolev.HDual := busemannPastSigma B T
    exact Measurable.of_eval hF
  have hpast : busemannPastSigma B T ≤ HermiteSobolev.completedSigma P.1 := by
    apply hbase.1.trans
    apply (iInf_le_of_le (T + 1) (iInf_le_of_le (show T < T + 1 by linarith) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hfuture : originalFutureNoise P.1 W T ≤ HermiteSobolev.completedSigma P.1 := by
    apply (iInf_le_of_le (T - 1) (iInf_le_of_le (show T - 1 < T by linarith) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hI : Measurable I := hIp.mono hpast le_rfl
  -- The heat factor is deterministic, and the normalized field is future measurable.
  let G : HermiteSobolev.HDual → C(TupleFutureGreenDomain T, ℝ) :=
    fun ω => tupleFutureGreen (Z ω) T
  have hGp : Measurable[originalFutureNoise P.1 W T] G := by
    let : MeasurableSpace HermiteSobolev.HDual := originalFutureNoise P.1 W T
    let : LocallyCompactSpace GreensCDRP.strictTimeOrderedQuadruples :=
      (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
        isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
    let : LocallyCompactSpace (TupleFutureGreenDomain T) :=
      (show IsClosed {q : GreensCDRP.strictTimeOrderedQuadruples | T ≤ q.1.1} from
        isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    have hn := (ContinuousMap.measurable_eval
      (⟨⟨q.1.1, (show q.1.1.1 ≤ q.1.1.2.2.1 from (show q.1.1.1 < q.1.1.2.2.1 from q.1.2).le)⟩, q.2⟩ : FutureNormalizedGreenDomain T)).comp
        (measurable_originalFutureNoise_green P.1 W Z hZ T)
    change Measurable (fun ω => GreensCDRP.heat (q.1.1.2.2.1 - q.1.1.1)
      (q.1.1.2.2.2 - q.1.1.2.1) * futureNormalizedGreen (Z ω) T ⟨⟨q.1.1, (show q.1.1.1 ≤ q.1.1.2.2.1 from (show q.1.1.1 < q.1.1.2.2.1 from q.1.2).le)⟩, q.2⟩)
    exact measurable_const.mul hn
  have hG : Measurable G := hGp.mono hfuture le_rfl
  have hind : IndepFun I G μ :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hbase.2 hIp.comap_le) hGp.comap_le
  -- The sample subtype has the completed original measure as its image.
  have hsub : Measure.map (Subtype.val : BusemannTupleSample P.1 B lam →
      @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1) (busemannTupleSampleMeasure P.1 B lam) = μ := by
    change Measure.map (Subtype.val : BusemannTupleSample P.1 B lam → _) (Measure.comap Subtype.val μ) = μ
    exact (map_comap_subtype_coe hdom.1 _).trans (Measure.restrict_eq_self_of_ae_mem hdom.2)
  let S : BusemannTupleSample P.1 B lam → Fin n → AppendixCExtension.State :=
    fun ω => busemannTupleState lam ⟨B ω.1, ω.2⟩ T
  have hS : S = I ∘ Subtype.val := by
    funext ω i
    exact (hFval i ω.1 (ω.2.2 T i)).symm
  have hcut : busemannTupleCutLaw P.1 Z B lam T = Measure.map (fun ω => (I ω, G ω)) μ := by
    change Measure.map (fun ω : BusemannTupleSample P.1 B lam => (S ω, G ω.1)) _ = _
    rw [hS]
    calc
      _ = Measure.map (fun ω => (I ω, G ω))
          (Measure.map (Subtype.val : BusemannTupleSample P.1 B lam →
            (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1))
            (busemannTupleSampleMeasure P.1 B lam)) :=
        (Measure.map_map (hI.prodMk hG) measurable_subtype_coe).symm
      _ = _ := congrArg (Measure.map (fun ω => (I ω, G ω))) hsub
  have htime : busemannTupleTimeLaw P.1 B lam T = Measure.map I μ := by
    change Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State => p T)
      (Measure.map (fun ω : BusemannTupleSample P.1 B lam => busemannTupleState lam ⟨B ω.1, ω.2⟩) _) = _
    have hpath : Measurable (fun ω : BusemannTupleSample P.1 B lam => busemannTupleState lam ⟨B ω.1, ω.2⟩) := (busemannTupleState_measurable lam).comp ((hB.1.comp measurable_subtype_coe).subtype_mk)
    rw [Measure.map_map (measurable_pi_apply T) hpath]
    change Measure.map S _ = _
    rw [hS]
    calc
      _ = Measure.map I (Measure.map (Subtype.val : BusemannTupleSample P.1 B lam →
          (@NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1))
          (busemannTupleSampleMeasure P.1 B lam)) :=
        (Measure.map_map hI measurable_subtype_coe).symm
      _ = _ := congrArg (Measure.map I) hsub
  rw [hcut, htime]
  exact hind.map_prod_eq_prod_map_map hI.aemeasurable hG.aemeasurable

end KPZErgodicity
end
