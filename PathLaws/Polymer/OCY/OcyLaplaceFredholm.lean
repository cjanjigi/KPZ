module

public import PathLaws.Polymer.OCY.OcyLaplaceFredholmCore
public import PathLaws.Polymer.OCY.SpectralEntranceAssembly
public import PathLaws.Polymer.OCY.QWhittakerLimit
public import PathLaws.Polymer.OCY.QWhittakerLaplace

@[expose] public section

open MeasureTheory PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

/-- BCF `OConYorFluctThm`, zero drift, with the external inputs discharged at wiring. -/
theorem ocy_laplace_fredholm (N : ℕ) (τ u : PositiveTime) :
    let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
    let f := fun B => Real.exp (-u.1 * ocyPartition N τ B)
    ∃ (hK : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r'))
      (hF : FredholmSeries volume (bcfOcyKernel N τ u hK)),
      Integrable f P ∧ Complex.ofReal (∫ B, f B ∂P) = fredholmDet volume (bcfOcyKernel N τ u hK) hF := by
  -- BCF 468–478: supply the spectral law, the q-limit, and the finite identity.
  exact ocy_laplace_fredholm_of_deps ocy_zero_drift_spectral_law
    (fun n t v => tendsto_q_whittaker_laplace_of_deps n t v ocy_zero_drift_spectral_law)
    q_whittaker_laplace_fredholm N τ u

end KPZErgodicity.GridTail
