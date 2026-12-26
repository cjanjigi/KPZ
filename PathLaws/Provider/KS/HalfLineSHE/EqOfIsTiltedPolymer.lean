module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.NegativeSurvival
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The ordered cylinders and terminal pin in S, `eq:Qdef`, lines 1628–1636
(KS-E38), determine the tilted law and hence the partition in `eq:phidef`. -/
theorem eq_of_isTiltedPolymer_provider (z : NormalizedGreenFunction) (θ : ℝ)
    (t : Ioi (0 : ℝ)) (x : ℝ) (hD : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hDpos : 0 < tiltedPartition z θ t x t.2 hD)
    (Q R : PathLaw 0 t) (hQ : IsTiltedPolymer z θ t x t.2 hD hDpos Q)
    (hR : IsTiltedPolymer z θ t x t.2 hD hDpos R) : Q = R := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  let e : GreensCDRP.Path 0 t → (Icc (0 : ℝ) t → ℝ) := fun X i => X i
  have he : Measurable e := .of_eval fun i => ContinuousMap.measurable_eval i
  -- The evaluation sigma-algebra on paths pulls back the product cylinders.
  suffices hmap : Q.toMeasure.map e = R.toMeasure.map e by
    have hcomap : (MeasurableSpace.pi : MeasurableSpace (Icc (0 : ℝ) t → ℝ)).comap e =
        inferInstanceAs (MeasurableSpace (GreensCDRP.Path 0 t)) := by
      change MeasurableSpace.comap e MeasurableSpace.pi = ContinuousMap.measurableSpace
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    apply Measure.ext
    intro A hA
    have hAc : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] A := hcomap.symm ▸ hA
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
    rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hmap]
  let M (F : Finset (Icc (0 : ℝ) t)) := Q.toMeasure.map (fun X (i : F) => X i)
  have hMQ : IsProjectiveLimit (Q.toMeasure.map e) M := fun F =>
    Measure.map_map (Finset.measurable_restrict F) he
  apply hMQ.unique
  intro F
  rw [Measure.map_map (Finset.measurable_restrict F) he]
  symm
  -- Sort the observations together with both endpoints.
  let a : Icc (0 : ℝ) t := ⟨0, le_rfl, t.2.le⟩
  let b : Icc (0 : ℝ) t := ⟨t, t.2.le, le_rfl⟩
  let T := insert a (insert b F)
  have ha : a ∈ T := Finset.mem_insert_self _ _
  have hb : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 1 < T.card :=
    Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h => t.2.ne' (congrArg Subtype.val h).symm⟩
  let n := T.card - 2
  have hn : T.card = n + 2 := by dsimp [n]; omega
  let o := T.orderIsoOfFin hn
  let τ (j : Fin (n + 2)) : Icc (0 : ℝ) t := (o j).1
  have hτ : StrictMono τ := (Subtype.strictMono_coe _).comp o.strictMono
  have ho (i : T) : τ (o.symm i) = i.1 := congrArg Subtype.val (o.apply_symm_apply i)
  have hleft : τ 0 = a :=
    le_antisymm ((hτ.monotone (Fin.zero_le (o.symm ⟨a, ha⟩))).trans_eq (ho ⟨a, ha⟩)) (τ 0).2.1
  have hright : τ (Fin.last (n + 1)) = b :=
    le_antisymm (τ (Fin.last (n + 1))).2.2
      ((ho ⟨b, hb⟩).symm.trans_le (hτ.monotone (Fin.le_last _)))
  let ι (i : F) := o.symm ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i.2)⟩
  have hι (i : F) : τ (ι i) = i.1 := ho _
  obtain ⟨_, _, _, hQm, _⟩ := hQ.2 n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  obtain ⟨_, _, _, hRm, _⟩ := hR.2 n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  -- Restore the terminal coordinate before projecting to the original observations.
  let g (u : Fin (n + 1) → ℝ) : F → ℝ := fun i => Fin.snoc (α := fun _ => ℝ) u x (ι i)
  have hg : Measurable g := Measurable.of_eval fun i => by
    apply Fin.lastCases (motive := fun j => Measurable (fun u : Fin (n + 1) → ℝ => Fin.snoc (α := fun _ => ℝ) u x j))
      ?_ (fun j => ?_) (ι i)
    · simpa only [Fin.snoc_last] using (measurable_const (a := x))
    · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j : Measurable (fun u : Fin (n + 1) → ℝ => u j))
  let f := pathGrid (fun i : Fin (n + 1) => τ i.castSucc)
  have hf : Measurable f := Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc)
  have heq (X : GreensCDRP.Path 0 t) (hX : X ⟨t, t.2.le, le_rfl⟩ = x) :
      (fun i : F => X i.1) = g (f X) := by
    have htuple (j : Fin (n + 2)) : X (τ j) = Fin.snoc (α := fun _ => ℝ) (f X) x j := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa only [hright, Fin.snoc_last] using hX
      · exact (Fin.snoc_castSucc (α := fun _ => ℝ) x (f X) k).symm
    funext i
    exact (congrArg X (hι i).symm).trans (htuple (ι i))
  calc
    _ = Q.toMeasure.map (g ∘ f) := Measure.map_congr (hQ.1.mono heq)
    _ = (pathMarginal Q (fun i : Fin (n + 1) => τ i.castSucc)).map g :=
      (Measure.map_map hg hf).symm
    _ = (pathMarginal R (fun i : Fin (n + 1) => τ i.castSucc)).map g :=
      congrArg (Measure.map g) (hQm.trans hRm.symm)
    _ = R.toMeasure.map (g ∘ f) := Measure.map_map hg hf
    _ = _ := (Measure.map_congr (hR.1.mono heq)).symm

end PathLaws.KS

end
