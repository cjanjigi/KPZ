module

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import PathLaws.Provider.KS.Spaces.PinnedClosed
import PathLaws.Provider.KS.Spaces.MemPinnedIff
import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory

private theorem continuous_expPinnedPair : Continuous expPinnedPair := by
  -- Joint density evaluation is continuous after the exponential height map.
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  fin_cases i
  · exact AppendixCExtension.continuous_profile_value_provider.comp
      (((continuous_expCKPZ.comp continuous_subtype_val).comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  · exact AppendixCExtension.continuous_profile_value_provider.comp
      (((continuous_expCKPZ.comp continuous_subtype_val).comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

private theorem injective_expPinnedPair : Function.Injective expPinnedPair := by
  -- Evaluating the two densities and canceling the real exponential recovers both heights.
  intro p q hpq
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext (funext fun x =>
      Real.exp_injective (congrArg (fun f : C(ℝ, Fin 2 → ℝ) => f x 0) hpq)))
  · exact Subtype.ext (Subtype.ext (funext fun x =>
      Real.exp_injective (congrArg (fun f : C(ℝ, Fin 2 → ℝ) => f x 1) hpq)))

/-- Equality of the joint pinned height laws is equivalent to equality of their compact-open
density laws. This law transfer is the formalization's own step, used to read off
Dunlap–Sørensen Proposition 2.10 (`prop:joint-stationarity`, S lines 1101–1107), which states
joint stationarity and cites GRASS-23, Theorem 1.1; the paper does not state this equivalence. -/
theorem pinnedPair_identDistrib_iff_exp_provider
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (F : Ω → HeightState × HeightState)
    (G : Ω' → HeightState × HeightState) :
    IdentDistrib F G P Q ↔ IdentDistrib (expPinnedPair ∘ F) (expPinnedPair ∘ G) P Q := by
  -- The pinned slice is the closed zero fiber of evaluation in the Polish height space.
  let : PolishSpace HeightProfile := GreensCDRP.Provider.ckpz_topology_polish.2
  have hp : pinned = {h : HeightProfile | h.1 0 = 0} := by
    ext h
    exact mem_pinned_iff_provider h
  have hclosed : IsClosed {h : HeightProfile | h.1 0 = 0} := by
    rw [← hp]
    exact pinned_closed_provider
  let : PolishSpace HeightState := hclosed.polishSpace
  have hemb : MeasurableEmbedding expPinnedPair :=
    continuous_expPinnedPair.measurableEmbedding injective_expPinnedPair
  constructor
  · -- Push the common height law through the exponential readout.
    intro h
    exact h.comp hemb.measurable
  · -- Recover almost-everywhere measurability and cancel the embedding on the two laws.
    intro h
    have hF : AEMeasurable F P := hemb.aemeasurable_comp_iff.mp h.aemeasurable_fst
    have hG : AEMeasurable G Q := hemb.aemeasurable_comp_iff.mp h.aemeasurable_snd
    refine ⟨hF, hG, hemb.map_injective ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hemb.measurable.aemeasurable hF,
      AEMeasurable.map_map_of_aemeasurable hemb.measurable.aemeasurable hG]
    exact h.map_eq

end PathLaws.KS

end
