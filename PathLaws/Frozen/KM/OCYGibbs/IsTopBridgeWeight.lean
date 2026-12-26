module

public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.TopBondPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

def is_top_bridge_weight (N : ℕ) (a b : ℝ) (ha : 0 < a) (η : EnsemblePaths N)
    (ρ : SegmentPaths a b → ℝ) : Prop :=
  ∀ p,
    Integrable (topBondPotential N a b ha η p)
      (volume.comap (Subtype.val : Set.Icc a b → ℝ)) ∧
    ρ p = Real.exp (-(∫ s : Set.Icc a b, topBondPotential N a b ha η p s
      ∂(volume.comap (Subtype.val : Set.Icc a b → ℝ))))

end PathLaws.Polymer.OCY

end
