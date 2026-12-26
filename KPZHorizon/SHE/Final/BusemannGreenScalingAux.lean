module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- The signed rescaling in H `Zbeq` is measurable for the coordinate sigma field. -/
theorem measurable_sheScaledBusemann (β : PositiveTemperature) :
    @Measurable _ _ signedCocycleSigma signedCocycleSigma (sheScaledBusemann β) := by
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  apply Measurable.of_comap_le
  simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro lam
  apply iSup_le
  intro sig
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  have hc : Measurable (fun b : SignedCocycle => b (lam / β.1 ^ 2) sig) :=
    Measurable.of_comap_le (le_iSup_of_le (lam / β.1 ^ 2)
      (le_iSup (fun sig => MeasurableSpace.comap
        (fun b : SignedCocycle => b (lam / β.1 ^ 2) sig) (borel ContinuousCocycle)) sig))
  change Measurable (fun b : SignedCocycle =>
    b (lam / β.1 ^ 2) sig
      ((β.1 ^ 4 * q.1.1, β.1 ^ 2 * q.1.2), (β.1 ^ 4 * q.2.1, β.1 ^ 2 * q.2.2)))
  exact (ContinuousMap.measurable_eval _).comp hc

end KPZHorizon
end
