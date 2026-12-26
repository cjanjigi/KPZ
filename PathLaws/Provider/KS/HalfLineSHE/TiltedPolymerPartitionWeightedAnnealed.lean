module

public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedAnnealedMass
public import PathLaws.Frozen.KS.HalfLineSHE.BridgeAnnealedMass
import PathLaws.Provider.KS.HalfLineSHE.TiltedPolymerPartitionWeightedAnnealedAux
import PathLaws.Frozen.KS.HalfLineGrid.TiltedPolymerQdef
import PathLaws.Measure.FiniteEvaluationExt
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Polymer.IntervalGrid
import PathLaws.Frozen.Brownian.BrownianBridgeLawEndpointsAe
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

private theorem measurable_tiltedPartitionWeight_comp {A : Type*} [MeasurableSpace A]
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z) (θ t x : ℝ) (ht : 0 < t)
    (y : A → ℝ) (hy : Measurable y) :
    Measurable (fun a => tiltedPartitionWeight (Z a) θ t x ht (y a)) :=
  (measurable_const.mul hy).exp.mul
    (measurable_physicalGreen_comp Z hZ ht y (fun _ => x) hy measurable_const)

private theorem measurable_tiltedPartition {A : Type*} [MeasurableSpace A]
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z) (θ t x : ℝ) (ht : 0 < t)
    (hD : ∀ a, Integrable (tiltedPartitionWeight (Z a) θ t x ht)) :
    Measurable (fun a => tiltedPartition (Z a) θ t x ht (hD a)) := by
  change Measurable (fun a => ∫ y, tiltedPartitionWeight (Z a) θ t x ht y)
  have hm : Measurable (fun p : A × ℝ => tiltedPartitionWeight (Z p.1) θ t x ht p.2) :=
    measurable_tiltedPartitionWeight_comp (Z ∘ Prod.fst) (hZ.comp measurable_fst)
      θ t x ht Prod.snd measurable_snd
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem exists_tiltedPolymerFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ) :
    Nonempty (TiltedPolymerFamily P W hW Z hZ θ t x) := by
  classical
  -- Take the common conull event for the tilted law and the positive Green field.
  obtain ⟨E₀, hE₀, hE₀ae, Q₀, hQ₀m, hQ₀⟩ := tiltedPolymer_qdef P W hW Z hZ
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  obtain ⟨N, hsub, hN, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hpos)
  let E := E₀ ∩ Nᶜ
  have hE : MeasurableSet E := hE₀.inter hN.compl
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := hE₀ae.and (ae_iff.mpr (by simpa using hNzero))
  let e (ω : E) : E₀ := ⟨ω, ω.2.1⟩
  let Q (ω : E) := Q₀ θ t t.2 x (e ω)
  have hQm : Measurable Q := (hQ₀m θ t t.2 x).comp (measurable_subtype_coe.subtype_mk)
  have hQ' (ω : E) := hQ₀ (e ω) θ t t.2 x
  choose hD hDpos hQ _ using hQ'
  have hp (ω : E) (s y r z : ℝ) (h : s < r) : 0 < physicalGreen (Z ω) r z s y h := by
    have hω := not_not.mp (fun hn => ω.2.2 (hsub hn))
    exact mul_pos (HeatKernel.heat_pos (sub_pos.mpr h) _) (hω s y r z 1 h.le)
  let μ := P.comap (Subtype.val : E → Ω)
  have hmap : Measure.map (Subtype.val : E → Ω) μ = P := by
    rw [map_comap_subtype_coe hE, Measure.restrict_eq_self_of_ae_mem hEae]
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
      (hmap.symm ▸ inferInstance)
  let T : E × ℝ → ℝ := fun p => tiltedPartitionWeight (Z p.1) θ t x t.2 p.2
  have hmT : Measurable T :=
    measurable_tiltedPartitionWeight_comp (Z ∘ Subtype.val ∘ Prod.fst)
      (hZ.1.comp (measurable_subtype_coe.comp measurable_fst)) θ t x t.2 Prod.snd measurable_snd
  have hnT (p : E × ℝ) : 0 ≤ T p := (mul_pos (Real.exp_pos _) (hp p.1 0 p.2 t x t.2)).le
  have hDm := measurable_tiltedPartition (Z ∘ Subtype.val) (hZ.1.comp measurable_subtype_coe)
    θ t x t.2 hD
  -- Tonelli exchanges the starting point integral and the environment expectation.
  have hmass :
      (∫⁻ ω : E, ENNReal.ofReal (tiltedPartition (Z ω) θ t x t.2 (hD ω)) ∂μ) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y) * heat t (x - y)) := by
    calc
      _ = ∫⁻ ω : E, (∫⁻ y, ENNReal.ofReal (T (ω, y))) ∂μ := by
        apply lintegral_congr
        intro ω
        exact ofReal_integral_eq_lintegral_ofReal (hD ω) (ae_of_all _ fun y => hnT (ω, y))
      _ = ∫⁻ y, ∫⁻ ω : E, ENNReal.ofReal (T (ω, y)) ∂μ :=
        lintegral_lintegral_swap hmT.ennreal_ofReal.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro y
        change (∫⁻ ω : E, ENNReal.ofReal (tiltedPartitionWeight (Z ω) θ t x t.2 y) ∂μ) = _
        rw [lintegral_conull_subtype P hE hEae
          (fun ω => ENNReal.ofReal (tiltedPartitionWeight (Z ω) θ t x t.2 y))]
        simp only [tiltedPartitionWeight, ENNReal.ofReal_mul (Real.exp_pos (θ * y)).le]
        rw [lintegral_const_mul _ ((measurable_physicalGreen_comp Z hZ.1 t.2 _ _
          measurable_const measurable_const).ennreal_ofReal),
          lintegral_physicalGreen P W hW Z hZ 0 y t x t.2, sub_zero]
  have hi := (lintegral_ofReal_ne_top_iff_integrable hDm.aestronglyMeasurable
    (ae_of_all μ fun ω => (hDpos ω).le)).mp
    (hmass.symm ▸ (lintegral_ofReal_ne_top_iff_integrable
      (integrable_tilted_heat θ t x t.2).1
      (ae_of_all volume fun y => mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _))).mpr
      (integrable_tilted_heat θ t x t.2))
  exact ⟨⟨E, hE, hEae, Q, hQm, hD, hDpos, hQ, hi⟩⟩

private theorem weighted_bind_apply {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (D : A → ℝ) (hD : Measurable D) (L : A → Measure B) (hL : Measurable L)
    {S : Set B} (hS : MeasurableSet S) :
    (μ.withDensity (fun a => ENNReal.ofReal (D a))).bind L S =
      ∫⁻ a, ENNReal.ofReal (D a) * L a S ∂μ := by
  rw [Measure.bind_apply hS hL.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul μ hD.ennreal_ofReal
    (show Measurable (fun a => L a S) from (Measure.measurable_coe hS).comp hL)

private theorem lintegral_polymer_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ) (Q : TiltedPolymerFamily P W hW Z hZ θ t x)
    {n : ℕ} (τ : Fin (n + 2) → Icc (0 : ℝ) (t : ℝ)) (hτ : StrictMono τ)
    (hzero : (τ 0).1 = 0) (htop : (τ (Fin.last (n + 1))).1 = t)
    {B : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) :
    (∫⁻ ω : Q.E, ENNReal.ofReal (tiltedPartition (Z ω) θ t x t.2 (Q.hD ω)) *
      (Q.Q ω).toMeasure (pathGrid (fun i : Fin (n + 1) => τ i.castSucc) ⁻¹' B)
      ∂(P.comap (Subtype.val : Q.E → Ω))) =
      ∫⁻ q in B, ENNReal.ofReal (tiltedPinnedWeight 1 θ x (fun i => (τ i).1)
        ((Subtype.strictMono_coe _).comp hτ) q) := by
  let times := fun i => (τ i).1
  have htimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
  let μ := P.comap (Subtype.val : Q.E → Ω)
  have hmap : Measure.map (Subtype.val : Q.E → Ω) μ = P := by
    rw [map_comap_subtype_coe Q.hE, Measure.restrict_eq_self_of_ae_mem Q.hEae]
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
      (hmap.symm ▸ inferInstance)
  let obs := pathGrid (fun i : Fin (n + 1) => τ i.castSucc)
  have hobs : Measurable obs := .of_eval fun _ => ContinuousMap.measurable_eval _
  let D (ω : Q.E) := tiltedPartition (Z ω) θ t x t.2 (Q.hD ω)
  let V (ω : Ω) (q : Fin (n + 1) → ℝ) := tiltedPinnedWeight (Z ω) θ x times htimes q
  have hmV : Measurable (fun p : Q.E × (Fin (n + 1) → ℝ) => V p.1 p.2) :=
    measurable_tiltedPinnedWeight_comp (Z ∘ Subtype.val ∘ Prod.fst)
      (hZ.1.comp (measurable_subtype_coe.comp measurable_fst)) θ x times htimes
      Prod.snd measurable_snd
  -- Cancel the quenched denominator on every ordered cylinder.
  have hcyl (ω : Q.E) :
      ENNReal.ofReal (D ω) * (Q.Q ω).toMeasure (obs ⁻¹' B) =
        ∫⁻ q in B, ENNReal.ofReal (V ω q) := by
    obtain ⟨_, _, _, hlaw, _⟩ := (Q.hQ ω).2 n τ hτ hzero htop
    change (Q.Q ω).toMeasure.map obs =
      volume.withDensity (fun q => ENNReal.ofReal (V ω q / D ω)) at hlaw
    have hmSlice : Measurable (fun q => ENNReal.ofReal (V ω q / D ω)) :=
      ((hmV.comp (measurable_const.prodMk measurable_id)).div_const (D ω)).ennreal_ofReal
    rw [← Measure.map_apply hobs hB, hlaw, withDensity_apply _ hB, ← lintegral_const_mul _ hmSlice]
    exact lintegral_congr fun q => by
      rw [← ENNReal.ofReal_mul (Q.hDpos ω).le, mul_div_cancel₀ _ (Q.hDpos ω).ne']
  -- Average the unnormalized density by Tonelli, then factor the slab means.
  calc
    _ = ∫⁻ ω : Q.E, (∫⁻ q in B, ENNReal.ofReal (V ω q)) ∂μ :=
      lintegral_congr hcyl
    _ = ∫⁻ q in B, ∫⁻ ω : Q.E, ENNReal.ofReal (V ω q) ∂μ :=
      lintegral_lintegral_swap hmV.ennreal_ofReal.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro q
      rw [lintegral_conull_subtype P Q.hE Q.hEae (fun ω => ENNReal.ofReal (V ω q))]
      exact lintegral_tiltedPinnedWeight P W hW Z hZ θ x times htimes q

private theorem eq_of_ordered_grid_laws {t : ℝ} (ht : 0 < t) (x : ℝ)
    (μ ν : Measure (GreensCDRP.Path 0 t)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ Y ∂μ, Y ⟨t, ht.le, le_rfl⟩ = x)
    (hν : ∀ᵐ Y ∂ν, Y ⟨t, ht.le, le_rfl⟩ = x)
    (hgrid : ∀ (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t), StrictMono τ →
      (τ 0).1 = 0 → (τ (Fin.last (n + 1))).1 = t →
      μ.map (pathGrid (fun i : Fin (n + 1) => τ i.castSucc)) =
        ν.map (pathGrid (fun i : Fin (n + 1) => τ i.castSucc))) : μ = ν := by
  classical
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set (Icc (0 : ℝ) t)) dense_univ
  intro F
  obtain ⟨n, τ, hτ, hleft, hright, hcover⟩ :=
    exists_sorted_path_grid 0 t ht (F.image fun r => r.1)
  let obs := pathGrid (fun i : Fin (n + 1) => τ i.castSucc)
  let pad (q : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.snoc q x
  have hpad : Measurable pad :=
    (continuous_id.finSnoc (A := fun _ : Fin (n + 2) => ℝ)
      (continuous_const (y := x))).measurable
  have hobs : Measurable obs := .of_eval fun _ => ContinuousMap.measurable_eval _
  -- Append the common terminal pin to recover the full sorted grid law.
  have hfull (L : Measure (GreensCDRP.Path 0 t))
      (hL : ∀ᵐ Y ∂L, Y ⟨t, ht.le, le_rfl⟩ = x) :
      L.map (pathGrid τ) = (L.map obs).map pad := by
    rw [Measure.map_map hpad hobs]
    apply Measure.map_congr
    filter_upwards [hL] with Y hY
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [pathGrid, hright, pad, Function.comp_apply, Fin.snoc_last] using hY
    · simp only [pathGrid, obs, pad, Function.comp_apply, Fin.snoc_castSucc]
  have hgrid' := hgrid n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  have hm := (hfull μ hμ).trans ((congrArg (Measure.map pad) hgrid').trans (hfull ν hν).symm)
  -- Project the sorted grid onto the original finite set of observations.
  have hex (r : F) : ∃ i, τ i = r.1.1 :=
    hcover _ (Finset.mem_image.mpr ⟨r.1, r.2, rfl⟩)
  choose ι hι using hex
  let proj (q : Fin (n + 2) → ℝ) (r : F) := q (ι r)
  have hproj : Measurable proj := .of_eval fun _ => measurable_pi_apply _
  have hτm : Measurable (pathGrid τ) := .of_eval fun _ => ContinuousMap.measurable_eval _
  have heq := congrArg (Measure.map proj) hm
  rw [Measure.map_map hproj hτm, Measure.map_map hproj hτm] at heq
  simpa only [proj, pathGrid, Function.comp_def, hι] using heq

/-- The partition-weighted annealed identity for S, `eq:Qdef`, used in KS-E42 for
`eq:limphi`. Ordered cylinders have the heat-weighted bridge densities after
averaging the independent Green factors. -/
theorem tiltedPolymer_partitionWeighted_annealed_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ t x : ℝ) (ht : 0 < t) :
    ∃ Q : TiltedPolymerFamily P W hW Z hZ θ ⟨t, ht⟩ x,
      ∀ A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A},
        ∃ hBridge : Integrable (bridgeAnnealedEventWeight θ ⟨t, ht⟩ x A),
        ∃ h : Integrable (partitionWeightedEventWeight Q A) (P.comap (Subtype.val : Q.E → Ω)),
          partitionWeightedAnnealedMass Q A h = bridgeAnnealedMass θ ⟨t, ht⟩ x A hBridge := by
  let T : Ioi (0 : ℝ) := ⟨t, ht⟩
  obtain ⟨Q⟩ := exists_tiltedPolymerFamily P W hW Z hZ θ T x
  let μ := P.comap (Subtype.val : Q.E → Ω)
  let D (ω : Q.E) := tiltedPartition (Z ω) θ t x ht (Q.hD ω)
  let H (y : ℝ) := Real.exp (θ * y) * heat t (x - y)
  let L (ω : Q.E) := (Q.Q ω).toMeasure
  let B (y : ℝ) := (bridgeLaw t x 0 y ht).toMeasure
  have hmD : Measurable D := measurable_tiltedPartition (Z ∘ Subtype.val)
    (hZ.1.comp measurable_subtype_coe) θ t x ht Q.hD
  have hiH : Integrable H := integrable_tilted_heat θ t x ht
  have hmH : Measurable H :=
    (measurable_const.mul measurable_id).exp.mul
      ((HeatKernel.continuous_heat_space t).measurable.comp (measurable_const.sub measurable_id))
  have hnH (y : ℝ) : 0 ≤ H y := mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _)
  have hmL : Measurable L := measurable_subtype_coe.comp Q.hQm
  have hmB : Measurable B := measurable_bridgeLaw_toMeasure ht x
  -- Form the two finite mixtures using their integrable total weights.
  let M := (μ.withDensity (fun ω => ENNReal.ofReal (D ω))).bind L
  let N := (volume.withDensity (fun y => ENNReal.ofReal (H y))).bind B
  have hM {A : Set (GreensCDRP.Path 0 t)} (hA : MeasurableSet A) :
      M A = ∫⁻ ω : Q.E, ENNReal.ofReal (D ω) * L ω A ∂μ :=
    weighted_bind_apply μ D hmD L hmL hA
  have hN {A : Set (GreensCDRP.Path 0 t)} (hA : MeasurableSet A) :
      N A = ∫⁻ y, ENNReal.ofReal (H y) * B y A :=
    weighted_bind_apply volume H hmH B hmB hA
  have : IsFiniteMeasure M := by
    constructor
    rw [hM MeasurableSet.univ]
    simp only [L, measure_univ, mul_one]
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable Q.hDint.1
      (ae_of_all μ fun ω => (Q.hDpos ω).le)).mpr Q.hDint)
  have : IsFiniteMeasure N := by
    constructor
    rw [hN MeasurableSet.univ]
    simp only [B, measure_univ, mul_one]
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hiH.1
      (ae_of_all volume hnH)).mpr hiH)
  -- Both mixtures inherit the terminal pin from their component measures.
  let Aend := {Y : GreensCDRP.Path 0 t | Y ⟨t, ht.le, le_rfl⟩ ≠ x}
  have hAend : MeasurableSet Aend :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const).compl
  have hMpin : ∀ᵐ Y ∂M, Y ⟨t, ht.le, le_rfl⟩ = x := by
    apply ae_iff.mpr
    rw [hM hAend]
    simp only [show ∀ ω, L ω Aend = 0 from fun ω => ae_iff.mp (Q.hQ ω).1,
      mul_zero, lintegral_zero]
  have hNpin : ∀ᵐ Y ∂N, Y ⟨t, ht.le, le_rfl⟩ = x := by
    apply ae_iff.mpr
    rw [hN hAend]
    have hzero (y : ℝ) : B y Aend = 0 := ae_iff.mp
      ((PathLaws.brownianBridgeLaw_endpoints_ae PathLaws.DL.standardWienerPathLaw
        PathLaws.DL.standardWienerPathLaw_isBrownian ht y x).mono fun _ h => h.2)
    simp only [hzero, mul_zero, lintegral_zero]
  -- The two cylinder calculations have the same heat density, so extend to Borel events.
  have heq : M = N := by
    apply eq_of_ordered_grid_laws ht x M N hMpin hNpin
    intro n τ hτ hzero htop
    have hobs : Measurable (pathGrid (fun i : Fin (n + 1) => τ i.castSucc)) :=
      .of_eval fun _ => ContinuousMap.measurable_eval _
    ext S hS
    rw [Measure.map_apply hobs hS, Measure.map_apply hobs hS,
      hM (hS.preimage hobs), hN (hS.preimage hobs)]
    exact (lintegral_polymer_grid P W hW Z hZ θ T x Q τ hτ hzero htop hS).trans
      (lintegral_bridgeLaw_prefix ht θ x τ hτ hzero htop hS).symm
  -- On each Borel event the real-valued weights are bounded by the total weights.
  refine ⟨Q, ?_⟩
  intro A
  have hmLA := (Measure.measurable_coe A.2).comp hmL
  have hmBA := (Measure.measurable_coe A.2).comp hmB
  have hi (ω : Q.E) : 0 ≤ partitionWeightedEventWeight Q A ω :=
    mul_nonneg (Q.hDpos ω).le measureReal_nonneg
  have hj (y : ℝ) : 0 ≤ bridgeAnnealedEventWeight θ T x A y :=
    mul_nonneg (hnH y) measureReal_nonneg
  have hI : Integrable (partitionWeightedEventWeight Q A) μ := by
    refine Q.hDint.mono' (hmD.mul hmLA.ennreal_toReal).aestronglyMeasurable ?_
    exact ae_of_all μ fun ω => by
      rw [Real.norm_of_nonneg (hi ω)]
      exact mul_le_of_le_one_right (Q.hDpos ω).le measureReal_le_one
  have hJ : Integrable (bridgeAnnealedEventWeight θ T x A) := by
    refine hiH.mono' (hmH.mul hmBA.ennreal_toReal).aestronglyMeasurable ?_
    exact ae_of_all volume fun y => by
      rw [Real.norm_of_nonneg (hj y)]
      exact mul_le_of_le_one_right (hnH y) measureReal_le_one
  refine ⟨hJ, hI, ?_⟩
  change (∫ ω, partitionWeightedEventWeight Q A ω ∂μ) =
    ∫ y, bridgeAnnealedEventWeight θ T x A y
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hi) hI.1,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all volume hj) hJ.1]
  have hleft (ω : Q.E) : ENNReal.ofReal (partitionWeightedEventWeight Q A ω) =
      ENNReal.ofReal (D ω) * L ω A.1 := by
    change ENNReal.ofReal (D ω * (L ω A.1).toReal) = _
    rw [ENNReal.ofReal_mul (Q.hDpos ω).le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hright (y : ℝ) : ENNReal.ofReal (bridgeAnnealedEventWeight θ T x A y) =
      ENNReal.ofReal (H y) * B y A.1 := by
    change ENNReal.ofReal (H y * (B y A.1).toReal) = _
    rw [ENNReal.ofReal_mul (hnH y), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_congr hleft, lintegral_congr hright, ← hM A.2, ← hN A.2, heq]

end PathLaws.KS

end
