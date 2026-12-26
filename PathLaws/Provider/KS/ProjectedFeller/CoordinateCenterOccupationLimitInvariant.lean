module

public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarKernel
public import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarRandomTimeLaw
import PathLaws.Frozen.KS.ProjectedFeller.CoordinateCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.OccupationLimitInvariant
import PathLaws.Frozen.KS.ProjectedFeller.PinnedScalarFeller
import PathLaws.Frozen.KS.ProjectedFeller.ProjectedKernelIsMarkov
import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLawEqOccupationLaw
import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

private theorem occupationLaw_map
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (e : E ≃ᵐ F) (C : Kernel (ℝ≥0 × E) E) [IsMarkovKernel C]
    (ν : ProbabilityMeasure E) (T : Ioi (0 : ℝ)) :
    let C' := C.comap (fun p => (p.1, e.symm p.2))
      (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))
    (occupationLaw C ν T).map e =
      @occupationLaw _ _ (C'.map e) (Kernel.IsMarkovKernel.map C' e.measurable) (ν.map e) T := by
  intro C'
  let times : Measure ℝ≥0 := ((uniformTime T).map Real.toNNReal).toMeasure
  let : IsProbabilityMeasure times :=
    inferInstanceAs (IsProbabilityMeasure ((uniformTime T).map Real.toNNReal).toMeasure)
  apply ProbabilityMeasure.toMeasure_injective
  change (C ∘ₘ times.prod ν.toMeasure).map e = C'.map e ∘ₘ times.prod (ν.toMeasure.map e)
  -- Push forward the initial law while leaving the independent time coordinate fixed.
  have hprod : times.prod (ν.toMeasure.map e) =
      (times.prod ν.toMeasure).map (Prod.map id e) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map times ν.toMeasure measurable_id e.measurable)
  rw [Measure.map_comp _ _ e.measurable, hprod]
  -- On each measurable target set, the change of variables cancels the comap.
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map ((C'.map e).measurable_coe hs) (measurable_id.prodMap e.measurable)]
  simp only [Kernel.map_apply _ e.measurable, Kernel.comap_apply, C']
  refine lintegral_congr fun a => ?_
  change (Measure.map e (C a)) s = (Measure.map e (C (a.1, e.symm (e a.2)))) s
  rw [e.symm_apply_apply]

/-- Pinned scalar occupation limits are invariant in Dunlap–Sørensen, Theorem 1.6(ii)
(`enu:convtomixture`), by the projected Feller property and the Krylov–Bogoliubov argument. -/
theorem coordinateCenter_occupation_limit_invariant_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (ν : ProbabilityMeasure (HeightTuple 1)) (T : ℕ → Ioi (0 : ℝ))
    (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure KPZErgodicity.HeightState)
    (hlim : Tendsto (fun n => pinnedScalarRandomTimeLaw P Z W hW hZ ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure (pinnedScalarKernel P Z W hW hZ) μ := by
  -- The pinned scalar transitions form a Feller semigroup on the Polish height state.
  let K := pinnedScalarKernel P Z W hW hZ
  obtain ⟨hK, hzero, hcomp, hFeller⟩ := pinnedScalar_feller P Z W hW hZ
  let : IsMarkovKernel K := hK
  let C := coordinateKernel (N := 1) P Z W hW hZ
  let : IsMarkovKernel C :=
    (projectedKernel_isMarkov ⊤ coordinateCenter (fun _ => Submodule.mem_top)
      (fun _ _ _ => rfl) P Z W hW hZ coordinateCenter_continuous).1
  let e := scalarStateHomeomorph.toMeasurableEquiv
  let ν₀ := oneTimeLaw ⊤ coordinateCenter (fun _ => Submodule.mem_top) (fun _ _ _ => rfl)
    P Z W hW hZ coordinateCenter_continuous ν 0
  -- Identify the independent uniform observation law before and after scalar evaluation.
  have hEq (u : Ioi (0 : ℝ)) :
      pinnedScalarRandomTimeLaw P Z W hW hZ ν u = occupationLaw K (ν₀.map e) u := by
    calc
      pinnedScalarRandomTimeLaw P Z W hW hZ ν u = (occupationLaw C ν₀ u).map e :=
        congrArg (fun ρ => ρ.map e)
          (randomTimeLaw_eq_occupationLaw ⊤ coordinateCenter (fun _ => Submodule.mem_top)
            (fun _ _ _ => rfl) P Z W hW hZ coordinateCenter_continuous ν u)
      _ = occupationLaw K (ν₀.map e) u := occupationLaw_map e C ν₀ u
  -- The weak limit is invariant by the general occupation-limit lemma.
  have hOcc : Tendsto (fun n => occupationLaw K (ν₀.map e) (T n)) atTop (𝓝 μ) := by
    simpa only [hEq] using hlim
  exact occupation_limit_invariant K hzero hcomp hFeller (ν₀.map e) T hT μ hOcc

end PathLaws.KS.ProjectedFeller
end
