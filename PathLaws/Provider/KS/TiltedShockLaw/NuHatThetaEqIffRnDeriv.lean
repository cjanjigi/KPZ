module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta
import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaProbability
import PathLaws.Frozen.KS.QueueLaw.NuThetaX0

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The density in S, `eq:RNderiv`, lines 535–539, characterizes the tilt among finite laws. -/
theorem nuHatTheta_eq_iff_rnDeriv_provider (θ : Ioi (0 : ℝ))
    (μ : Measure (HeightState × HeightState)) [IsFiniteMeasure μ] :
    μ = nuHatTheta θ ↔ μ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        μ.rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ := by
  obtain ⟨hprob, ha, hd⟩ := nuHatTheta_probability θ
  let := hprob
  let := (nuTheta_X0 θ).1
  refine ⟨fun h => h.symm ▸ ⟨ha, hd⟩, fun ⟨haμ, hdμ⟩ => ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq _ _ ha, ← Measure.withDensity_rnDeriv_eq _ _ haμ]
  apply withDensity_congr_ae
  filter_upwards [hdμ, hd] with p ⟨hp, hμ⟩ ⟨_, hν⟩
  exact hμ.trans hν.symm

end PathLaws.KS.TiltedShockLawLocal

end
