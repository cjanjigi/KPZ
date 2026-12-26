-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

/-- The temperature-one CDRP gives a unique continuous physical KPZ height evolution
on a single full-probability event for all initial data and ordered times.
Dunlap–Sørensen, `eq:KPZ` in `sec:preliminaries` (lines 859–874), via Green
Corollary `cor:KPZ`.

Proof outline: specialize `GreensCDRP.kpz_height_continuous_ae` at inverse temperature one
and intersect its event with the event of the Green field's reciprocal polynomial lower bound.
Apply `GreensCDRP.she_solution_value_of_pos_finite` to the exponential of the initial height.
It supplies integrability, positivity and the real convolution value in the logarithm. The
initial value comes from the Green height map. The equal-time and strict-time formulas
determine every value by extensionality. -/
theorem physical_evolution_existsUnique_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃! H : PhysicalHeightEvolution, is_physical_evolution (Z ω) H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physical_evolution_existsUnique_ae_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
