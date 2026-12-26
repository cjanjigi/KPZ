module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import PathLaws.Frozen.KS.PairAttraction.PinnedPairEvolution
public import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackDensity
public import PathLaws.Frozen.KS.PairAttraction.PullbackPair
public import PathLaws.Frozen.KS.PairAttraction.ForwardPair
public import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianWeight
public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import PathLaws.Provider.KS.PairAttraction.Instances

import PathLaws.Provider.KS.PairAttraction.PinnedPairIdentDistribIffExp
import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib
import PathLaws.Measure.FiniteEvaluationExt
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZHorizon.SHE.NormalizedBoundaryReadout

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- The temporal invariance step of `prop:spatially-homog-convergence`, using
`eq:Z_shift` with one common shift for both initial profiles. -/
theorem forwardPair_identDistrib_pullbackPair
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (p : HeightProfile × HeightProfile) (t : Ioi (0 : ℝ)) :
    IdentDistrib (fun ω => forwardPair (H ω) p t) (fun ω => pullbackPair (H ω) p t) P P := by
  have ht : -(t : ℝ) < 0 := neg_lt_zero.mpr t.2
  -- Read both pinned profiles from the same Green slab on the interval [0, t].
  let datum : Fin 2 → HeightProfile := ![p.1, p.2]
  let density : C(ℝ, Fin 2 → ℝ) :=
    ⟨fun y i => Real.exp ((datum i).1 y),
      continuous_pi fun i => Real.continuous_exp.comp (datum i).2.1⟩
  let eval (n : ℕ) (x : Fin n → ℝ) (g : ContinuousGreen) (j : Fin n) (i : Fin 2) :=
    KPZHorizon.normalizedSheFiniteEvaluation t.1 t.2 x (g, density) i j
  have meval (n : ℕ) (x : Fin n → ℝ) : Measurable (eval n x) := by
    have hm := (KPZHorizon.measurable_normalizedSheFiniteEvaluation t.1 t.2 x).comp
      (measurable_id.prodMk (measurable_const (a := density)))
    exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) j).comp ((measurable_pi_apply i).comp hm)
  -- The physical formula identifies the readout on either interval. Its
  -- endpoint convolutions are integrable and strictly positive by hH.
  have hread (ω : Ω) (hω : is_physical_evolution (Z ω) (H ω))
      (k : ContinuousGreen) (s u : ℝ) (hsu : s < u)
      (hk : ∀ x y, k ⟨(0, y, t.1, x), t.2⟩ = physicalGreen (Z ω) u x s y hsu)
      (n : ℕ) (x : Fin n → ℝ) (j : Fin n) (i : Fin 2) :
      eval n x k j i = expPinnedPair (pinnedPairEvolution (H ω) s u hsu.le p) (x j) i := by
    obtain ⟨_, hpos, hval⟩ := hω.2.1 (datum i) s u hsu (x j)
    obtain ⟨_, hpos₀, hval₀⟩ := hω.2.1 (datum i) s u hsu 0
    have hpin :
        expPinnedPair (pinnedPairEvolution (H ω) s u hsu.le p) (x j) i =
          Real.exp ((H ω (datum i, ⟨(s, u), hsu.le⟩)).1 (x j) -
            (H ω (datum i, ⟨(s, u), hsu.le⟩)).1 0) := by
      fin_cases i <;> simp only [expPinnedPair, ContinuousMap.coe_mk, pinnedPairEvolution,
        spatialCenterPinned, spatialCenterHeight, spatialCenter, zero_add] <;> rfl
    rw [hpin, hval, hval₀, Real.exp_sub, Real.exp_log hpos, Real.exp_log hpos₀]
    simp only [eval, KPZHorizon.normalizedSheFiniteEvaluation, hk, density, ContinuousMap.coe_mk]
  have hforward (n : ℕ) (x : Fin n → ℝ) :
      eval n x ∘ (fun ω => continuousGreen (Z ω)) =ᵐ[P]
        fun ω j => expPinnedPair (forwardPair (H ω) p t) (x j) := by
    filter_upwards [hH] with ω hω
    funext j i
    exact hread ω hω _ 0 t.1 t.2 (fun _ _ => rfl) n x j i
  have hpullback (n : ℕ) (x : Fin n → ℝ) :
      eval n x ∘ (fun ω => shiftedGreen (Z ω) (-t.1) 0) =ᵐ[P]
        fun ω j => expPinnedPair (pullbackPair (H ω) p t) (x j) := by
    filter_upwards [hH] with ω hω
    funext j i
    apply hread ω hω _ (-t.1) 0 ht _ n x j i
    intro a y
    change continuousGreen (Z ω) ⟨(0 + -t.1, y + 0, t.1 + -t.1, a + 0), _⟩ =
      continuousGreen (Z ω) ⟨(-t.1, y, 0, a), ht⟩
    congr 1
    apply Subtype.ext
    simp only [zero_add, add_zero, add_neg_cancel]
  -- Time translation preserves the joint kernel law, hence every joint finite
  -- readout law and the full continuous density-pair law.
  have hshift := (continuousGreen_shift_identDistrib_provider P W hW Z hZ (-t.1) 0).symm
  have hlaw (n : ℕ) (x : Fin n → ℝ) := hshift.comp (meval n x)
  apply (pinnedPair_identDistrib_iff_exp_provider P P _ _).mpr
  apply PathLaws.identDistrib_continuous_of_fin_eval
  · apply PathLaws.aemeasurable_continuousMap_of_eval
    intro x
    exact ((measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
      (hlaw 1 (fun _ => x)).aemeasurable_fst).congr
      ((hforward 1 (fun _ => x)).mono fun _ hx => congrFun hx 0)
  · apply PathLaws.aemeasurable_continuousMap_of_eval
    intro x
    exact ((measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
      (hlaw 1 (fun _ => x)).aemeasurable_snd).congr
      ((hpullback 1 (fun _ => x)).mono fun _ hx => congrFun hx 0)
  · intro n x
    exact (IdentDistrib.of_ae_eq (hlaw n x).aemeasurable_fst (hforward n x)).symm.trans
      ((hlaw n x).trans (IdentDistrib.of_ae_eq (hlaw n x).aemeasurable_snd (hpullback n x)))


end PathLaws.KS

end
