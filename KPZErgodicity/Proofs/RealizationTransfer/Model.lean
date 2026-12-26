module

public import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleExistsAeUnique
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- `thm:She1`, `phi-def`, `app:RDS`: this is a definitional readout of the supplied model's probability, noise, Green field, and temporal action. -/
theorem AdmissibleRealization.sheModel_data_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z) :
    let M := A.sheModel Z hZ
    M.probability = A.probability ∧ M.noise = A.noise ∧ M.green = Z ∧
      ∀ r ω, M.noiseShift r ω = A.action (.shift r 0) ω := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r ω
  rfl

/-- `phi-def`, `app:RDS`: the sealed `she_cocycle_exists_ae_unique_provider` constructs the cocycle for the supplied model; its certificate identifies `N.theta` with the model shift, which the model definition identifies with the prescribed temporal action. -/
theorem AdmissibleRealization.exists_she_cocycle_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z) :
    let M := A.sheModel Z hZ
    ∃ (N : AppendixE.WhiteNoiseBase A.probability) (D : SHECocycle N),
      is_she_cocycle M N D ∧ ∀ r ω, N.theta r ω = A.action (.shift r 0) ω := by
  dsimp only
  obtain ⟨N, D, hN, _hunique⟩ := she_cocycle_exists_ae_unique_provider (A.sheModel Z hZ)
  refine ⟨N, D, hN, ?_⟩
  intro r ω
  -- The certificate gives the model shift; the model data gives the prescribed action.
  rw [(hN.2.1 r ω)]
  rfl

end KPZErgodicity.RealizationTransfer.Proofs

end
