module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationActionPreserving

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The SHE model of `thm:She1` with the given Z, retaining Ω, ℙ, W and time translations. -/
noncomputable def AdmissibleRealization.sheModel {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z) : SHEModel Ω := by
  letI := A.topology
  let θ (r : ℝ) : Ω ≃ᵐ Ω :=
    ⟨(A.action (.shift r 0)).toEquiv, (A.action_preserving _).measurable,
      (A.hypotheses.2.2.2.2.2.1 _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨.shift r 0, rfl⟩))).measurable⟩
  refine ⟨A.topology, A.hypotheses.1, A.hypotheses.2.1, A.probability,
    A.hypotheses.2.2.2.1, A.hypotheses.2.2.1, A.noise, A.hypotheses.2.2.2.2.1, Z, hZ,
    θ, ?_, A.shift_add, fun r => (A.action (.shift r 0)).continuous, fun r => A.action_preserving (.shift r 0), ?_⟩
  · intro ω
    change A.action (.shift 0 0) ω = ω
    exact (A.action (.shift 0 0)).injective (by simpa only [zero_add] using (A.shift_add 0 0 ω).symm)
  · intro r f g hg
    change (fun ω => A.noise f (A.action (.shift r 0) ω)) =ᵐ[A.probability] A.noise g
    have heq : A.U.1 (.shift (-r) 0) f = g := Lp.ext ((A.U.2 (.shift (-r) 0) f).trans hg.symm)
    filter_upwards [A.hypotheses.2.2.2.2.2.2.1 (.shift r 0) f] with ω hω
    simpa only [inverseSymmetry, neg_zero, heq] using hω

end KPZErgodicity.RealizationTransfer

end
