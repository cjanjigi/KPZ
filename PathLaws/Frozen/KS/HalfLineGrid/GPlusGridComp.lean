-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Polymer.GridCoordinates
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Setting.GreenFunction
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.G
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KS.HalfLineGrid.GridHeatWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
import PathLaws.Provider.KS.HalfLineGrid.GPlusGridComp

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- Composition across an interior mesh cut in S, `eq:Geps+KC`,
with the strict cut inequalities of KS-E41.

Proof outline: split the ordered product at the cut and apply Fubini over the
two meshes and the positive coordinate at the cut. Free heat convolution
bounds the absolute integral. -/
theorem GPlusGrid_comp (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (k : ℤ)
    (hsk : s < k * (ε : ℝ)) (hkt : k * (ε : ℝ) < t) :
    ∃ hLeft : ∀ z, IntegrableOn (gridHeatWeight ε (k * (ε : ℝ)) ⟨t, hkt⟩ z x) (positiveOrthant _),
    ∃ hRight : ∀ z, IntegrableOn (gridHeatWeight ε s ⟨k * (ε : ℝ), hsk⟩ y z) (positiveOrthant _),
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hsk.trans hkt⟩ y x) (positiveOrthant _),
      let f := fun z => GPlusGrid ε t x (k * (ε : ℝ)) z hkt (hLeft z) *
        GPlusGrid ε (k * (ε : ℝ)) z s y hsk (hRight z)
      IntegrableOn f (Ioi 0) ∧
        (∫ z in Ioi 0, f z) = GPlusGrid ε t x s y (hsk.trans hkt) h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlusGrid_comp_provider ε t x s y k hsk hkt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
