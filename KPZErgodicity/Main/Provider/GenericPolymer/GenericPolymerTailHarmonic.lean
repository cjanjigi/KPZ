module

public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Fin.Tuple
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericTailIntegrand
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUnique
public import KPZErgodicity.Main.GenericPolymer.MeasurableFamily

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

private theorem genericDensity_continuous (γ : AppendixCExtension.Gamma)
    (r t : ℝ) (hrt : r < t) :
    Continuous (fun p : ℝ × ℝ => genericPolymerDensity γ r t hrt p.1 p.2) := by
  have hg : Continuous (fun p : ℝ × ℝ =>
      (⟨(r, p.1, t, p.2), hrt⟩ : GreensCDRP.strictTimeOrderedQuadruples)) :=
    (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).subtype_mk _
  have hb : Continuous (fun p : ℝ × ℝ => (t, p.2, r, p.1)) :=
    continuous_const.prodMk (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
  exact (γ.1.continuous.comp hg).mul (Real.continuous_exp.comp (γ.2.continuous.comp hb))

private theorem genericMeshDensity_measurable (γ : AppendixCExtension.Gamma)
    (t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (genericPolymerMeshDensity γ t y n τ hτ) := by
  have hu (j : Fin (n + 1)) :
      Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u y j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using (measurable_const (a := y))
    · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply i)
  unfold genericPolymerMeshDensity
  apply Finset.measurable_prod
  intro i _
  exact (genericDensity_continuous γ _ _ (hτ (Fin.castSucc_lt_succ (i := i)))).measurable.comp
    ((hu i.castSucc).prodMk (hu i.succ))

private theorem genericMeshDensity_nonneg (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (u : Fin n → ℝ) :
    0 ≤ genericPolymerMeshDensity γ t y n τ hτ u :=
  Finset.prod_nonneg fun _ _ =>
    (mul_pos (hpos _ _ _ _ _) (Real.exp_pos _)).le

private def appendTerminal {s t : ℝ} (hst : s < t) {n : ℕ}
    (τ : Fin (n + 1) → Set.Iic s) : Fin (n + 2) → Set.Iic t :=
  Fin.snoc (fun i => ⟨(τ i).1, (τ i).2.trans hst.le⟩) ⟨t, le_rfl⟩

private theorem appendTerminal_strictMono {s t : ℝ} (hst : s < t) {n : ℕ}
    {τ : Fin (n + 1) → Set.Iic s} (hτ : StrictMono τ) :
    StrictMono (appendTerminal hst τ) := by
  unfold appendTerminal
  rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
  exact ⟨fun _ _ hij => hτ hij, fun i _ => (τ i).2.trans_lt hst,
    fun i hi => (not_le_of_gt (Fin.castSucc_lt_last i) hi).elim⟩

private theorem genericMeshDensity_append (γ : AppendixCExtension.Gamma)
    {s t : ℝ} (hst : s < t) (y x : ℝ) {n : ℕ}
    (τ : Fin (n + 1) → Set.Iic s) (hτ : StrictMono τ) (hτs : (τ (Fin.last n)).1 = s)
    (u : Fin n → ℝ) :
    genericPolymerMeshDensity γ t y (n + 1) (appendTerminal hst τ)
        (appendTerminal_strictMono hst hτ) (Fin.snoc u x) =
      genericPolymerMeshDensity γ s x n τ hτ u * genericPolymerDensity γ s t hst x y := by
  -- The earlier edges stay in the short mesh and the last edge leaves the cut.
  unfold genericPolymerMeshDensity
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [appendTerminal, Fin.succ_castSucc, Fin.snoc_castSucc]
  · simp only [appendTerminal, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, hτs]

private theorem genericWholePath_measurable (t : ℝ) : Measurable (genericWholePath t) := by
  exact ContinuousMap.measurable_iff_eval.2 fun r =>
    ContinuousMap.measurable_eval (⟨min r t, min_le_right r t⟩ : Set.Iic t)

private theorem genericWholeLaw_mesh (γ : AppendixCExtension.Gamma)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (t y : ℝ) {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (hτt : (τ (Fin.last n)).1 = t) :
    (genericWholeLaw t (Q t y)).toMeasure.map (fun X (i : Fin n) => X (τ i.castSucc).1) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n τ hτ u)) := by
  have he : Measurable (fun (X : C(ℝ, ℝ)) (i : Fin n) => X (τ i.castSucc).1) :=
    .of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc).1
  -- Constant continuation keeps all mesh evaluations at their original times.
  rw [genericWholeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map he (genericWholePath_measurable t), ← (hQ t y).2 n τ hτ hτt]
  congr 1
  funext X i
  change X ⟨min (τ i.castSucc).1 t, _⟩ = X (τ i.castSucc)
  congr 1
  exact Subtype.ext (min_eq_left (τ i.castSucc).2)

/-- This fills an omitted step in the proof of `harmonic`: split off the
density of `X_s`, then integrate the earlier mesh under the law rooted at
`(s, x)`. -/
private theorem generic_whole_law_mesh_eq_bind (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    {s t : ℝ} (hst : s < t) (y : ℝ)
    (hK : Measurable (fun x => (genericWholeLaw s (Q s x)).toMeasure))
    {n : ℕ} (τ : Fin (n + 1) → Set.Iic s) (hτ : StrictMono τ)
    (hτs : (τ (Fin.last n)).1 = s) :
    (genericWholeLaw t (Q t y)).toMeasure.map (fun X (i : Fin n) => X (τ i.castSucc).1) =
      ((volume.withDensity (fun x => ENNReal.ofReal (genericPolymerDensity γ s t hst x y))).bind
        (fun x => (genericWholeLaw s (Q s x)).toMeasure)).map
          (fun X (i : Fin n) => X (τ i.castSucc).1) := by
  classical
  let e : C(ℝ, ℝ) → (Fin n → ℝ) := fun X i => X (τ i.castSucc).1
  let init : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun u i => u i.castSucc
  let τ' := appendTerminal hst τ
  let hτ' := appendTerminal_strictMono hst hτ
  let D : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y (n + 1) τ' hτ' u)
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (genericPolymerDensity γ s t hst x y)
  let Dₛ : ℝ → (Fin n → ℝ) → ℝ≥0∞ :=
    fun x u => ENNReal.ofReal (genericPolymerMeshDensity γ s x n τ hτ u)
  have he : Measurable e := .of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc).1
  have hi : Measurable init := .of_eval fun i => measurable_pi_apply i.castSucc
  have hD : Measurable D := (genericMeshDensity_measurable γ t y _ τ' hτ').ennreal_ofReal
  have hd : Measurable d :=
    ((genericDensity_continuous γ s t hst).measurable.comp
      (measurable_id.prodMk (measurable_const (a := y)))).ennreal_ofReal
  have hDₛ (x : ℝ) : Measurable (Dₛ x) :=
    (genericMeshDensity_measurable γ s x n τ hτ).ennreal_ofReal
  have hlong := genericWholeLaw_mesh γ Q hQ t y τ' hτ'
    (by simp only [τ', appendTerminal, Fin.snoc_last])
  have hshort (x : ℝ) : (genericWholeLaw s (Q s x)).toMeasure.map e =
      volume.withDensity (Dₛ x) := genericWholeLaw_mesh γ Q hQ s x τ hτ hτs
  -- Project the extended mesh onto its strictly earlier coordinates.
  have hproject : (genericWholeLaw t (Q t y)).toMeasure.map e =
      (volume.withDensity D).map init := by
    rw [← hlong, Measure.map_map hi (.of_eval fun i => ContinuousMap.measurable_eval _)]
    congr 1
    funext X i
    simp only [Function.comp_def, e, init, τ', appendTerminal, Fin.snoc_castSucc]
  -- Write the marginal as a product integral with the cut coordinate first.
  apply Measure.ext
  intro B hB
  change (genericWholeLaw t (Q t y)).toMeasure.map e B =
    ((volume.withDensity d).bind (fun x => (genericWholeLaw s (Q s x)).toMeasure)).map e B
  rw [hproject, Measure.map_apply hi hB, withDensity_apply D (hi hB),
    ← lintegral_indicator (hi hB), Measure.map_apply he hB, Measure.bind_apply (he hB) hK.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul volume hd
      (g := fun x => (genericWholeLaw s (Q s x)).toMeasure (e ⁻¹' B))
      ((Measure.measurable_coe (he hB)).comp hK)]
  let split := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hspl (p : ℝ × (Fin n → ℝ)) : split p = Fin.snoc p.2 p.1 := by
    simp only [split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_last']
  have hprod : Measurable (fun p => (init ⁻¹' B).indicator D (split p)) :=
    (hD.indicator (hi hB)).comp split.measurable
  rw [hsplit.lintegral_map_equiv ((init ⁻¹' B).indicator D),
    Measure.volume_eq_prod, lintegral_prod _ hprod.aemeasurable]
  apply lintegral_congr
  intro x
  -- The last density factor is independent of the earlier coordinates.
  have hf (u : Fin n → ℝ) : (init ⁻¹' B).indicator D (split (x, u)) =
      d x * B.indicator (Dₛ x) u := by
    rw [hspl]
    by_cases hu : u ∈ B
    · have hu' : Fin.snoc u x ∈ init ⁻¹' B := by simpa [init] using hu
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
      dsimp only [D, d, Dₛ]
      rw [genericMeshDensity_append γ hst y x τ hτ hτs,
        ENNReal.ofReal_mul (genericMeshDensity_nonneg γ hpos s x n τ hτ u), mul_comm]
    · have hu' : Fin.snoc u x ∉ init ⁻¹' B := by simpa [init] using hu
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]
  simp_rw [hf]
  rw [lintegral_const_mul _ ((hDₛ x).indicator hB), lintegral_indicator hB,
    ← withDensity_apply (Dₛ x) hB, ← hshort, Measure.map_apply he hB]
  rfl

private theorem generic_whole_law_restrict_eq_bind (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    {s t : ℝ} (hst : s < t) (y : ℝ)
    (hK : Measurable (fun x => (genericWholeLaw s (Q s x)).toMeasure))
    [IsProbabilityMeasure (volume.withDensity
      (fun x => ENNReal.ofReal (genericPolymerDensity γ s t hst x y)))] :
    (genericWholeLaw t (Q t y)).toMeasure.map
        (fun X : C(ℝ, ℝ) => X.restrict (Set.Iio s)) =
      ((volume.withDensity (fun x => ENNReal.ofReal (genericPolymerDensity γ s t hst x y))).bind
        (fun x => (genericWholeLaw s (Q s x)).toMeasure)).map
          (fun X : C(ℝ, ℝ) => X.restrict (Set.Iio s)) := by
  classical
  let μ := (genericWholeLaw t (Q t y)).toMeasure
  let ρ := volume.withDensity (fun x => ENNReal.ofReal (genericPolymerDensity γ s t hst x y))
  let κ := fun x => (genericWholeLaw s (Q s x)).toMeasure
  let R : C(ℝ, ℝ) → C(Set.Iio s, ℝ) := fun X => X.restrict (Set.Iio s)
  let : LocallyCompactSpace (Set.Iio s) := isOpen_Iio.locallyCompactSpace
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun u =>
    ContinuousMap.measurable_eval u.1
  let : IsProbabilityMeasure (ρ.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]⟩
  -- The pi-system of finite cylinders generates the restriction field.
  change μ.map R = (ρ.bind κ).map R
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
  intro F
  -- Sort the observation times and append the cut to the resulting mesh.
  let o := F.orderIsoOfFin rfl
  let times : Fin F.card → Set.Iic s := fun i => ⟨(o i).1.1.1, (o i).1.1.2.le⟩
  let τ : Fin (F.card + 1) → Set.Iic s := Fin.snoc times ⟨s, le_rfl⟩
  have hτ : StrictMono τ := by
    change StrictMono (Fin.snoc times (⟨s, le_rfl⟩ : Set.Iic s))
    rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨fun _ _ hij => o.strictMono hij, fun i _ => (o i).1.1.2,
      fun i hi => (not_le_of_gt (Fin.castSucc_lt_last i) hi).elim⟩
  have hτs : (τ (Fin.last F.card)).1 = s := by simp only [τ, Fin.snoc_last]
  have hmesh := generic_whole_law_mesh_eq_bind γ hpos Q hQ hst y hK τ hτ hτs
  -- Undo the sorting to compare the original finite set of evaluations.
  let reorder : (Fin F.card → ℝ) → (F → ℝ) := fun z i => z (o.symm i)
  have hreorder : Measurable reorder := .of_eval fun i => measurable_pi_apply (o.symm i)
  have heval : Measurable (fun (X : C(ℝ, ℝ)) (i : Fin F.card) => X (τ i.castSucc).1) :=
    .of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc).1
  have hF : Measurable (fun (X : C(Set.Iio s, ℝ)) (u : F) => X u.1.1) :=
    .of_eval fun u => ContinuousMap.measurable_eval u.1.1
  have heq : reorder ∘ (fun (X : C(ℝ, ℝ)) (i : Fin F.card) => X (τ i.castSucc).1) =
      (fun (X : C(Set.Iio s, ℝ)) (u : F) => X u.1.1) ∘ R := by
    funext X u
    simp only [Function.comp_apply, reorder, τ, Fin.snoc_castSucc, times,
      OrderIso.apply_symm_apply, R, ContinuousMap.restrict_apply]
  have h := congrArg (fun m : Measure (Fin F.card → ℝ) => m.map reorder) hmesh
  simpa only [Measure.map_map hreorder heval, heq, Measure.map_map hF hR] using h

private theorem tail_event_preimage_past {G : Set C(ℝ, ℝ)}
    (hG : @MeasurableSet _ genericPathTail G) (s : ℝ) :
    ∃ B : Set C(Set.Iio s, ℝ), MeasurableSet B ∧
      G = (fun X : C(ℝ, ℝ) => X.restrict (Set.Iio s)) ⁻¹' B := by
  -- Every tail event is measurable at some negative cut strictly before s.
  let r := min s 0 - 1
  have hrs : r < s := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hr : r < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hGr : @MeasurableSet _ (genericPathPast r) G :=
    (iInf_le (fun a : {a : ℝ // a < 0} => genericPathPast a.1) ⟨r, hr⟩) G hG
  obtain ⟨A, hA, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hGr
  let e : C(Set.Iio s, ℝ) → (Set.Iic r → ℝ) := fun X u => X ⟨u.1, u.2.trans_lt hrs⟩
  have he : Measurable e := .of_eval fun u =>
    ContinuousMap.measurable_eval (⟨u.1, u.2.trans_lt hrs⟩ : Set.Iio s)
  exact ⟨e ⁻¹' A, he hA, hpre.symm⟩

private theorem generic_tail_harmonic_at_cut (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (G : Set C(ℝ, ℝ)) (hG : @MeasurableSet _ genericPathTail G)
    {s t : ℝ} (hst : s < t) (y : ℝ)
    (hK : Measurable (fun x => (genericWholeLaw s (Q s x)).toMeasure))
    (hnormal : Integrable (fun x => genericPolymerDensity γ s t hst x y) volume ∧
      (∫ x, genericPolymerDensity γ s t hst x y) = 1) :
    Integrable (genericTailIntegrand γ Q G s t hst y) volume ∧
      (genericWholeLaw t (Q t y)).toMeasure.real G =
        ∫ x, genericTailIntegrand γ Q G s t hst y x := by
  let d := fun x => genericPolymerDensity γ s t hst x y
  let κ := fun x => (genericWholeLaw s (Q s x)).toMeasure
  let ρ := volume.withDensity (fun x => ENNReal.ofReal (d x))
  let R : C(ℝ, ℝ) → C(Set.Iio s, ℝ) := fun X => X.restrict (Set.Iio s)
  obtain ⟨B, hB, hGB⟩ := tail_event_preimage_past hG s
  let : LocallyCompactSpace (Set.Iio s) := isOpen_Iio.locallyCompactSpace
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun u =>
    ContinuousMap.measurable_eval u.1
  have hGm : MeasurableSet G := hGB ▸ hR hB
  have hd0 (x : ℝ) : 0 ≤ d x := (mul_pos (hpos s t hst x y) (Real.exp_pos _)).le
  have hκG : Measurable (fun x => κ x G) := (Measure.measurable_coe hGm).comp hK
  -- Normalization and the probability bound provide an integrable majorant.
  let : IsProbabilityMeasure ρ := ⟨by
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hnormal.1 (ae_of_all _ hd0), hnormal.2,
      ENNReal.ofReal_one]⟩
  have hint : Integrable (genericTailIntegrand γ Q G s t hst y) volume :=
    hnormal.1.mono_nonneg (hnormal.1.aestronglyMeasurable.mul
      hκG.ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (hd0 x) measureReal_nonneg)
      (ae_of_all _ fun x => mul_le_of_le_one_right (hd0 x) measureReal_le_one)
  refine ⟨hint, ?_⟩
  -- Apply equality on the restriction field to the same event in both laws.
  have hrestrict := generic_whole_law_restrict_eq_bind γ hpos Q hQ hst y hK
  have hprob : (genericWholeLaw t (Q t y)).toMeasure G = ρ.bind κ G := by
    rw [hGB, ← Measure.map_apply hR hB, ← Measure.map_apply hR hB]
    exact congrArg (fun m : Measure C(Set.Iio s, ℝ) => m B) hrestrict
  -- Convert the mixture of event probabilities to the real-valued integral.
  have hd : Measurable (fun x => ENNReal.ofReal (d x)) :=
    ((genericDensity_continuous γ s t hst).measurable.comp
      (measurable_id.prodMk (measurable_const (a := y)))).ennreal_ofReal
  rw [measureReal_def, hprob, Measure.bind_apply hGm hK.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hκG]
  have hmul (x : ℝ) :
      (fun z => ENNReal.ofReal (d z)) x * κ x G =
        ENNReal.ofReal (genericTailIntegrand γ Q G s t hst y x) := by
    change ENNReal.ofReal (d x) * κ x G = ENNReal.ofReal (d x * (κ x G).toReal)
    rw [ENNReal.ofReal_mul (hd0 x), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [Pi.mul_apply, hmul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => mul_nonneg (hd0 x) measureReal_nonneg), ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => mul_nonneg (hd0 x) measureReal_nonneg

universe u

/-- The tail probability identity in `harmonic` follows by conditioning at the earlier cut.
The assumed dependencies are `stationary_extension_properties_provider` from
`KM-PROVE-MAIN-EXTENSION`, `generic_polymer_exists_unique_provider` from
`KM-PROVE-MAIN-GENERIC-EXISTS`, and `exists_measurable_generic_polymer_family` from
`KM-PROVE-MAIN-GENERIC-MEAS`. -/
theorem generic_polymer_tail_harmonic_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_stationary_extension_properties_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (_hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
        (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
          (∀ r x s y t z : ℝ,
            genericCocycle γ r x s y + genericCocycle γ s y t z =
              genericCocycle γ r x t z) ∧
          (∀ (s x r t y : ℝ) (hrt : r < t),
            Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
            Real.exp (genericCocycle γ s x t y) =
              ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
          ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
        ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
          Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_generic_polymer_exists_unique_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (_hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
          (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
            Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
            (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
              ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X)
    (h_exists_measurable_generic_polymer_family :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (_hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
        ∃ (E : Set AppendixCExtension.Gamma), MeasurableSet E ∧ ν E = 1 ∧
          ∃ Q : E → GenericPolymerFamily,
            (∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) ∧
            ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2))) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ genericPathTail G →
          ∀ (s t y : ℝ) (hst : s < t),
            Integrable (genericTailIntegrand γ Q G s t hst y) volume ∧
            (genericWholeLaw t (Q t y)).toMeasure.real G =
              ∫ x, genericTailIntegrand γ Q G s t hst y x := by
  -- Work on the common event of positivity, normalization, and measurable selection.
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨⟨E₁, hE₁, hν₁, h₁⟩, _⟩ := h_stationary_extension_properties_provider M P hP ν hν
  obtain ⟨E₂, hE₂, hν₂, h₂⟩ := h_generic_polymer_exists_unique_provider M P hP ν hν
  obtain ⟨E₃, hE₃, hν₃, Q₃, hQ₃, hmeas⟩ :=
    h_exists_measurable_generic_polymer_family M P hP ν hν
  refine ⟨(E₁ ∩ E₂) ∩ E₃, (hE₁.inter hE₂).inter hE₃, ?_, ?_⟩
  · exact (mem_ae_iff_prob_eq_one ((hE₁.inter hE₂).inter hE₃)).1
      (Filter.inter_mem (Filter.inter_mem ((mem_ae_iff_prob_eq_one hE₁).2 hν₁)
        ((mem_ae_iff_prob_eq_one hE₂).2 hν₂)) ((mem_ae_iff_prob_eq_one hE₃).2 hν₃))
  intro γ hγ Q hQ G hG s t y hst
  obtain ⟨⟨hγ₁, hγ₂⟩, hγ₃⟩ := hγ
  obtain ⟨⟨_, _, huniq⟩, hnormal, _⟩ := h₂ γ hγ₂
  -- Uniqueness identifies the selected family with the given family at every root.
  have hsame : Q = Q₃ ⟨γ, hγ₃⟩ :=
    (huniq Q hQ).trans (huniq _ (hQ₃ ⟨γ, hγ₃⟩)).symm
  have hK : Measurable (fun x => (genericWholeLaw s (Q s x)).toMeasure) := by
    rw [hsame]
    exact measurable_subtype_coe.comp ((hmeas s).comp
      (measurable_const.prodMk measurable_id))
  exact generic_tail_harmonic_at_cut γ (h₁ γ hγ₁).1 Q hQ G hG hst y hK (hnormal s t hst y)

end KPZErgodicity

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

/-- The generic polymer tail probability identity follows by conditioning at an earlier cut.
Source: `harmonic` (KM-PLAN-MAIN-PROOFS, Part 1 interface). -/
theorem generic_polymer_tail_harmonic_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : KPZErgodicity.AppendixCExtension.SHEModel Ω)
    (P : Measure KPZErgodicity.AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : KPZErgodicity.AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure KPZErgodicity.AppendixCExtension.Gamma)
    (hν : KPZErgodicity.AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set KPZErgodicity.AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : KPZErgodicity.GenericPolymerFamily,
        KPZErgodicity.is_generic_polymer_family γ Q →
        ∀ G : Set C(ℝ, ℝ), @MeasurableSet _ KPZErgodicity.genericPathTail G →
          ∀ (s t y : ℝ) (hst : s < t),
            Integrable (KPZErgodicity.genericTailIntegrand γ Q G s t hst y) volume ∧
            (KPZErgodicity.genericWholeLaw t (Q t y)).toMeasure.real G =
              ∫ x, KPZErgodicity.genericTailIntegrand γ Q G s t hst y x := by
  exact generic_polymer_tail_harmonic_provider_of_deps M P hP ν hν
    KPZErgodicity.stationary_extension_properties_provider
    KPZErgodicity.generic_polymer_exists_unique_provider
    KPZErgodicity.exists_measurable_generic_polymer_family

end KPZErgodicity

end
