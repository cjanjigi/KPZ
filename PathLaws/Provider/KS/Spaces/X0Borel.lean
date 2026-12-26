module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Provider.KS.Spaces.YBorel
import PathLaws.Provider.KS.Spaces.PinnedClosed
import PathLaws.Provider.KS.Spaces.X0BorelAux
import GreensCDRP.Topology.Provider.CKPZTopologyPolish

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

noncomputable local instance instMeasurableSpaceCkpzPairX0Borel : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.instMeasurableSpace

/-- S asserts the Borel property for `eq:X0thetadef` at lines 850–855 without proof.
The Lean proof supplies the omitted details using rational comparisons for strict increase
and intersections with both projection preimages of the closed pinned slice. The CKPZ
Polishness cited in S, lines 806–807, supplies the product-Borel identification. -/
theorem X0_borel_provider (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (X0 θ) := by
  let _ : BorelSpace ↥GreensCDRP.ckpz := ⟨rfl⟩
  let _ : PolishSpace ↥GreensCDRP.ckpz := GreensCDRP.Provider.ckpz_topology_polish.2
  let _ : BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := Prod.borelSpace
  -- The product of the coordinate Borel spaces is the Borel space of the product.
  have hProductBorel :
      @BorelSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) _ Prod.instMeasurableSpace :=
    Prod.borelSpace
  have hY : MeasurableSet (Y θ) := Y_borel_provider θ
  -- Transfer the strict-increase event from the product Borel space to the product instance.
  have hMono := measurableSet_ckpz_strictMono_difference
  change @MeasurableSet _ (borel _) _ at hMono
  rw [← hProductBorel.measurable_eq] at hMono
  -- The unpinned space imposes the slope limits and strict increase.
  have hX : MeasurableSet (X θ) := by
    change MeasurableSet (Y θ ∩ {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz |
      StrictMono (fun x : ℝ => p.2.1 x - p.1.1 x)})
    exact hY.inter hMono
  -- Closedness of the pinned slice gives a measurable preimage under each projection.
  have hPinned : MeasurableSet pinned := pinned_closed_provider.measurableSet
  have hFirst : MeasurableSet {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | p.1 ∈ pinned} :=
    hPinned.preimage continuous_fst.measurable
  have hSecond : MeasurableSet {p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz | p.2 ∈ pinned} :=
    hPinned.preimage continuous_snd.measurable
  change MeasurableSet {p | p ∈ X θ ∧ p.1 ∈ pinned ∧ p.2 ∈ pinned}
  exact hX.inter (hFirst.inter hSecond)

end PathLaws.KS

end
