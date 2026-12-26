module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityTuple
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HeightRepresentatives
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityPathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTuplePathLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer AppendixCExtension
open MeasureTheory HermiteSobolev

/-- The restricted density law agrees with the canonical tuple law of `thm:inv-n.i`. -/
theorem canonical_density_path_law_eq {n : ℕ} (P : Measure HDual)
    (B : HDual → SignedCocycle) (lam : Fin n → ℝ)
    (hm : @Measurable _ _ (completedSigma P) signedCocycleSigma B)
    (hd : @MeasurableSet _ (completedSigma P) {ω | B ω ∈ busemannTupleDomain lam}) :
    @densityPathLaw HDual (completedSigma P) n (completedMeasure P) B lam hm hd =
      busemannTuplePathLaw P B lam := by
  rfl

/-- The normalized density readout gives the height profile in `thm:KPZinv-n.i`. -/
theorem height_representative_density_readout {Ω : Type*} {n : ℕ}
    (B : Ω → SignedCocycle) (lam : Fin n → ℝ) (ω : TupleSample B lam)
    (t : ℝ) (i : Fin n) (x : ℝ) :
    (heightRepresentatives (fun t i => logDensityState (densityTuple B lam ω t i)) t i).1 x =
      B ω.1 (lam i) .minus ((t,0),(t,x)) := by
  -- Take the logarithm of the normalized exponential readout.
  change Real.log (Real.exp (B ω.1 (lam i) .minus ((t, 0), (t, x)))) = _
  exact Real.log_exp _

end KPZErgodicity.RealizationTransfer.Proofs

end
