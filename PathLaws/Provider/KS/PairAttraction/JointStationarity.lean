module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import PathLaws.Frozen.KS.PairAttraction.PinnedPairEvolution
public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import PathLaws.Provider.KS.PairAttraction.Instances

import PathLaws.Provider.KS.PairAttraction.JointStationarityAux
import KPZHorizon.Frozen.SHE.HorizonInvariant.SheHorizonInvariant
import KPZHorizon.Frozen.SHE.Green.SheGreenShiftInvariant
import KPZHorizon.SHE.NormalizedBoundaryReadout
import KPZHorizon.SemiDiscrete
import KPZHorizon.Provider.SHE.Busemann.ExistsSheBusemannProcessAux
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import KPZErgodicity.AppendixC.FieldCarriers
import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

open KPZHorizon

private theorem expPinnedPair_embedding : MeasurableEmbedding expPinnedPair := by
  let _ : PolishSpace HeightProfile := GreensCDRP.ckpz_topology_polish.2
  have hpath : Continuous (fun f : HeightProfile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  let _ : PolishSpace HeightState :=
    (isClosed_eq ((continuous_eval_const 0).comp hpath) continuous_const).polishSpace
  have hcont : Continuous expPinnedPair := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_exp.comp
        (((hpath.comp (continuous_subtype_val.comp continuous_fst)).comp continuous_fst).eval
          continuous_snd)
    · exact Real.continuous_exp.comp
        (((hpath.comp (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).eval
          continuous_snd)
  exact hcont.measurableEmbedding (by
    intro p q h
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext x
      exact Real.exp_injective (congrArg (fun f : C(ℝ, Fin 2 → ℝ) => f x 0) h)
    · apply Subtype.ext
      apply Subtype.ext
      funext x
      exact Real.exp_injective (congrArg (fun f : C(ℝ, Fin 2 → ℝ) => f x 1) h))

-- Observe exactly the two spatial endpoints on a fixed time slab.
private def slabProjection (s t : ℝ) (hst : s < t) :
    C(ℝ × ℝ, ↥strictTimeOrderedQuadruples) :=
  ⟨fun xy => ⟨(s, xy.1, t, xy.2), hst⟩, by fun_prop⟩

private def spatialProjection : C(↥strictTimeOrderedQuadruples, ℝ × ℝ) :=
  ⟨fun p => (p.1.2.1, p.1.2.2.2), by fun_prop⟩

private theorem measurable_physical_slab {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s t : ℝ) (hst : s < t) :
    Measurable[noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)]
      (fun ω => (sheGreen (Z ω) 1).comp (slabProjection s t hst)) := by
  refine (@ContinuousMap.measurable_iff_eval (ℝ × ℝ) ℝ _ _ _ _ _ _ _ _ Ω
    (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) _).mpr fun xy => ?_
  have hread := measurable_noiseSigma_rnField_apply P W Z hZ s xy.1 t xy.2 1 hst
  exact (measurable_const.mul hread).mono
    (noiseSigma_mono P W (EReal.coe_lt_coe_iff.mpr hst) (EReal.coe_lt_top s) le_rfl le_top) le_rfl

private theorem physical_density_ratio (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (s t : ℝ) (hst : s < t)
    (f : HeightState × HeightState) (x : ℝ) (i : Fin 2) :
    let num := fun y => physicalGreen z t x s y hst * expPinnedPair f y i
    let den := fun y => physicalGreen z t 0 s y hst * expPinnedPair f y i
    Integrable num ∧ Integrable den ∧ 0 < (∫ y, den y) ∧
      expPinnedPair (pinnedPairEvolution H s t hst.le (f.1.1, f.2.1)) x i =
        (∫ y, num y) / (∫ y, den y) := by
  have hcoord (g : HeightState) :
      let num := fun y => physicalGreen z t x s y hst * Real.exp (g.1.1 y)
      let den := fun y => physicalGreen z t 0 s y hst * Real.exp (g.1.1 y)
      Integrable num ∧ Integrable den ∧ 0 < (∫ y, den y) ∧
        Real.exp ((spatialCenterPinned 0 (H (g.1, ⟨(s, t), hst.le⟩))).1.1 x) =
          (∫ y, num y) / (∫ y, den y) := by
    have hx := hH.2.1 g.1 s t hst x
    have h0 := hH.2.1 g.1 s t hst 0
    refine ⟨hx.1, h0.1, h0.2.1, ?_⟩
    change Real.exp ((H (g.1, ⟨(s, t), hst.le⟩)).1 (0 + x) -
      (H (g.1, ⟨(s, t), hst.le⟩)).1 0) = _
    rw [zero_add, hx.2.2, h0.2.2, Real.exp_sub, Real.exp_log hx.2.1, Real.exp_log h0.2.1]
  fin_cases i
  · exact hcoord f.1
  · exact hcoord f.2

/-- A pinned height pair with the independent initial law ν_θ retains that
law under the shared KPZ evolution and coordinatewise pinning
(S, Proposition 2.10, `prop:joint-stationarity`, citing GRASS-23, Theorem 1.1). -/
theorem joint_stationarity_provider (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (s : ℝ) (F : Ω → HeightState × HeightState)
    (hF : HasLaw F (nuTheta θ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P) :
    ∀ (t : ℝ) (hst : s < t),
      HasLaw (fun ω => pinnedPairEvolution (H ω) s t hst.le ((F ω).1.1, (F ω).2.1))
        (nuTheta θ) P := by
  intro t hst
  -- Match the initial pair to the two-direction horizon at unit temperature.
  obtain ⟨μ, lam, _, hμ, hdensity⟩ := exists_ks_horizon_density_law θ
  let : IsProbabilityMeasure μ := hμ.1
  let e := horizonExpProjection unitTemperature lam.1
  have me : Measurable e := measurable_horizonExpProjection unitTemperature lam.1
  let r := t - s
  have hr : 0 < r := sub_pos.mpr hst
  let K (ω : Ω) := sheGreen (Z ω) (1 : ℝ)
  have mK : Measurable K := by
    exact (KPZHorizon.measurable_she_green 1).comp hZ.1
  -- The product realization and KH `thm:SHEinvar` give the stationarity part of
  -- GRASS-23, Theorem 1.1, cited in Proposition 2.10.
  let R := P.prod μ
  have hsnd : MeasurePreserving Prod.snd R μ := measurePreserving_snd
  obtain ⟨S, _, _, PS, hPSprob, hPSmap, U, mU, hU, hUlaw⟩ :=
    she_horizon_invariant R unitTemperature μ hμ Prod.snd measurable_snd hsnd.map_eq
      (fun h p => W h p.1)
      (isWhiteNoise_comp_measurePreserving measurePreserving_fst hW)
      (fun p => Z p.1) (isNormalizedGreenField_prod_fst μ hZ)
      (indepFun_prod mK measurable_id).symm r hr 2 lam
  let : IsProbabilityMeasure PS := hPSprob
  -- Shift the Green slab from the actual interval to the interval starting at zero.
  let L (ω : Ω) := (K ω).comp (slabProjection s t hst)
  let L₀ (ω : Ω) := (K ω).comp (slabProjection 0 r hr)
  have mLband : Measurable[noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)] L :=
    measurable_physical_slab P W Z hZ s t hst
  have mL : Measurable L := mLband.mono (noiseSigma_le P W hW.1 _ _ _) le_rfl
  have mread : Measurable (fun g : C(↥strictTimeOrderedQuadruples, ℝ) =>
      g.comp (slabProjection 0 r hr)) :=
    (ContinuousMap.continuous_precomp (slabProjection 0 r hr)).measurable
  have mL₀ : Measurable L₀ := mread.comp mK
  have hLlaw : IdentDistrib L₀ L P P := by
    have hshift := (she_green_shift_invariant P W hW Z hZ 1 zero_lt_one s 0).comp mread
    refine hshift.trans (IdentDistrib.of_ae_eq hshift.aemeasurable_snd
      (Eventually.of_forall fun ω => ?_))
    ext xy
    change K ω ⟨(0 + s, xy.1 + 0, r + s, xy.2 + 0), _⟩ = K ω ⟨(s, xy.1, t, xy.2), hst⟩
    congr 1
    apply Subtype.ext
    simp only [zero_add, add_zero, r, sub_add_cancel]
  -- Independence identifies both data-and-kernel laws with the same product law.
  let input (ω : Ω) := (L ω, expPinnedPair (F ω))
  let inputH (p : Ω × HorizonPath) := (L₀ p.1, e p.2)
  have mE := expPinnedPair_embedding.measurable
  have hmF := mE.comp_aemeasurable hF.aemeasurable
  have hIL : IndepFun L (expPinnedPair ∘ F) P := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    exact indep_of_indep_of_le hIndep.symm mLband.comap_le
      (mE.comp (comap_measurable F)).comap_le
  have mIH : Measurable inputH := (mL₀.comp measurable_fst).prodMk (me.comp measurable_snd)
  have hin : IdentDistrib input (inputH ∘ (Subtype.val : S → Ω × HorizonPath)) P PS := by
    refine ⟨mL.aemeasurable.prodMk hmF, (mIH.comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [← Measure.map_map mIH measurable_subtype_coe, hPSmap]
    change P.map (fun ω => (L ω, (expPinnedPair ∘ F) ω)) = R.map (Prod.map L₀ e)
    rw [hIL.map_prod_eq_prod_map_map mL.aemeasurable hmF,
      ← AEMeasurable.map_map_of_aemeasurable mE.aemeasurable hF.aemeasurable,
      hF.map_eq, hdensity, ← hLlaw.map_eq, ← Measure.map_prod_map P μ mL₀ me]
  -- The normalized integrals can be evaluated from the slab at every spatial mesh.
  let out (ω : Ω) := pinnedPairEvolution (H ω) s t hst.le ((F ω).1.1, (F ω).2.1)
  let V := expPinnedPair ∘ out
  let eval (n : ℕ) (y : Fin n → ℝ)
      (p : C(ℝ × ℝ, ℝ) × C(ℝ, Fin 2 → ℝ)) (j : Fin n) (i : Fin 2) :=
    normalizedSheFiniteEvaluation r hr y (p.1.comp spatialProjection, p.2) i j
  have meval (n : ℕ) (y : Fin n → ℝ) : Measurable (eval n y) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
      ((measurable_normalizedSheFiniteEvaluation r hr y).comp
        (((ContinuousMap.continuous_precomp spatialProjection).measurable.comp measurable_fst).prodMk
          measurable_snd))
  have hV (n : ℕ) (y : Fin n → ℝ) :
      eval n y ∘ input =ᵐ[P] fun ω j => V ω (y j) := by
    filter_upwards [hH] with ω hω
    funext j i
    exact (physical_density_ratio (Z ω) (H ω) hω s t hst (F ω) (y j) i).2.2.2.symm
  have hUeval (n : ℕ) (y : Fin n → ℝ) :
      eval n y ∘ inputH ∘ (Subtype.val : S → Ω × HorizonPath) =ᵐ[PS]
        fun p j => U p (y j) := Eventually.of_forall fun p => by
    funext j i
    exact ((normalized_she_boundary_integral_formula (Z p.1.1) unitTemperature r hr
      (e p.1.2) (U p) (hU p)).2.2 (y j) i).symm
  have mV : AEMeasurable V P := by
    let D := Set.range ((↑) : ℚ → ℝ)
    let : Countable D := (Set.countable_range ((↑) : ℚ → ℝ)).to_subtype
    apply PathLaws.aemeasurable_continuousMap_of_eval_on_dense D Rat.denseRange_cast
    intro x
    have hm := ((measurable_pi_apply (0 : Fin 1)).comp
      ((meval 1 (fun _ => x.1)))).comp_aemeasurable hin.aemeasurable_fst
    exact hm.congr ((hV 1 (fun _ => x.1)).mono fun ω hω => congrFun hω 0)
  have hout : IdentDistrib V U P PS := by
    apply PathLaws.identDistrib_continuous_of_fin_eval mV mU.aemeasurable
    intro n y
    have heval := hin.comp (meval n y)
    exact (IdentDistrib.of_ae_eq heval.aemeasurable_fst (hV n y)).symm.trans
      (heval.trans (IdentDistrib.of_ae_eq heval.aemeasurable_snd (hUeval n y)))
  -- The Borel embedding recovers the height-pair law from its density law.
  have mout := expPinnedPair_embedding.aemeasurable_comp_iff.mp mV
  refine ⟨mout, expPinnedPair_embedding.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable mE.aemeasurable mout, hdensity]
  exact (hout.trans hUlaw).map_eq

end PathLaws.KS

end
