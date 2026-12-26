module

import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Provider.KS.Spaces.XBorelAux
public import PathLaws.Provider.KS.Spaces.YBorel
import GreensCDRP.Topology.Provider.CKPZTopologyPolish

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

noncomputable local instance instMeasurableSpaceCkpzPairXBorel : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.instMeasurableSpace

/-- The Borel assertion for `eq:Xthetadef` (S, lines 850–855) is stated without proof.
The rational strict comparisons of height differences fill that omitted proof. -/
theorem X_borel_provider (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (X θ) := by
  have hstrict : @MeasurableSet _ (borel (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz))
      {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz |
      StrictMono (fun x => p.2.1 x - p.1.1 x)} := by
    let : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := borel _
    let : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := ⟨rfl⟩
    apply OpenMathHelpers.x_borel_measurableSet_strictMono
    · intro p
      exact p.2.2.1.sub p.1.2.1
    · intro q
      exact ((continuous_height_eval q).comp continuous_snd).measurable.sub
        ((continuous_height_eval q).comp continuous_fst).measurable
  -- Polishness (S, lines 806–807) supplies second countability for the product Borel identity.
  have hprod : (inferInstance : MeasurableSpace ↥GreensCDRP.ckpz).prod
      (inferInstance : MeasurableSpace ↥GreensCDRP.ckpz) =
      borel (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := by
    let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
    let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
    exact (Prod.borelSpace : @BorelSpace _ _ Prod.instMeasurableSpace).measurable_eq
  have hY := Y_borel_provider θ
  change @MeasurableSet _ ((inferInstance : MeasurableSpace ↥GreensCDRP.ckpz).prod (inferInstance : MeasurableSpace ↥GreensCDRP.ckpz)) (Y θ) at hY
  rw [hprod] at hY
  change @MeasurableSet _ ((inferInstance : MeasurableSpace ↥GreensCDRP.ckpz).prod (inferInstance : MeasurableSpace ↥GreensCDRP.ckpz)) (X θ)
  rw [hprod]
  exact hY.inter hstrict

end PathLaws.KS
end
