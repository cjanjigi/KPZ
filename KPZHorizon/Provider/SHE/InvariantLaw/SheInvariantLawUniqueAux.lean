module

public import KPZHorizon.SHE.InvariantTupleRealization
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import KPZHorizon.Frozen.SHE.InvariantLaw.SheTupleInvariantLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZHorizon

/-- H `thm:SHE_Buse_unique`, KH-E34: the invariant law applies to any
continuous realization of the same normalized Green ratios. -/
theorem invariant_ratio_law_of_she_tuple_invariant_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (Z : GreensCDRP.NormalizedGreenField Ω)
    (β : PathLaws.Queues.PositiveTemperature)
    (g : Ω → Fin k → ℝ → KPZErgodicity.AppendixC.PositiveReal)
    (hstat : she_tuple_invariant_law μ Z β g)
    (t : ℝ) (ht : 0 < t) (U : Ω → C(ℝ, Fin k → ℝ))
    (hU : ∀ᵐ ω ∂μ, is_she_tuple_evolution (Z ω) β (g ω) t (U ω)) :
    @IdentDistrib Ω Ω (ℝ → Fin k → ℝ) inferInstance inferInstance
      (sheTupleFunctionSigma k) (fun ω x i => U ω x i)
      (fun ω x i => (g ω i x : ℝ)) μ μ := by
  let : MeasurableSpace (ℝ → Fin k → ℝ) := sheTupleFunctionSigma k
  obtain ⟨V, hV, hlaw⟩ := hstat t ht
  -- The two normalized ratios have the same numerator and denominator.
  have heq : (fun ω x i => V ω x i) =ᵐ[μ] (fun ω x i => U ω x i) := by
    filter_upwards [hV, hU] with ω hVω hUω
    funext y i
    obtain ⟨h₀, hᵧ, _, _, _, _, hVeq⟩ := hVω y i
    obtain ⟨h₀', hᵧ', _, _, _, _, hUeq⟩ := hUω y i
    exact hVeq.trans hUeq.symm
  exact (IdentDistrib.of_ae_eq hlaw.aemeasurable_fst heq).symm.trans hlaw

/-- H `thm:SHE_Buse_unique`, KH-E34: invariant density data have a
measurable continuous realization, and all normalized evolutions have its law.
This applies `exists_measurable_continuous_initial_tuple_of_invariant_ratio_law`. -/
theorem exists_invariant_tuple_realization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PathLaws.Queues.PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (g : Ω → Fin k → ℝ → KPZErgodicity.AppendixC.PositiveReal)
    (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k, g ω i ∈ sheStaticInitialDataClass (lam i))
    (hstat : she_tuple_invariant_law μ Z β g) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ t : ℝ, 0 < t → ∀ U : Ω → C(ℝ, Fin k → ℝ),
        (∀ᵐ ω ∂μ, is_she_tuple_evolution (Z ω) β (g ω) t (U ω)) →
          IdentDistrib U G μ μ := by
  -- Transfer the existential stationarity statement to all ratio realizations.
  have hs : ∀ t : ℝ, 0 < t → ∀ U : Ω → C(ℝ, Fin k → ℝ),
      (∀ᵐ ω ∂μ, is_she_tuple_evolution (Z ω) β (g ω) t (U ω)) →
      @IdentDistrib Ω Ω (ℝ → Fin k → ℝ) inferInstance inferInstance
        (sheTupleFunctionSigma k) (fun ω x i => U ω x i)
        (fun ω x i => (g ω i x : ℝ)) μ μ :=
    fun t ht U hU => invariant_ratio_law_of_she_tuple_invariant_law μ Z β g hstat t ht U hU
  -- The accepted realization theorem applies to this universal formulation.
  obtain ⟨G, hG, heq, hlaw⟩ :=
    exists_measurable_continuous_initial_tuple_of_invariant_ratio_law μ W hW Z hZ
      β k lam g hg hclass hs
  exact ⟨G, hG, heq, hlaw⟩

/-- H `thm:SHE_Buse_unique`, KH-E1: an almost surely equal continuous
realization retains independence of the whole initial tuple from the noise. -/
theorem indep_continuous_tuple_of_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (m : MeasurableSpace Ω) (f : Ω → ℝ → Fin k → ℝ)
    (G : Ω → C(ℝ, Fin k → ℝ))
    (hf : Indep (MeasurableSpace.comap f (sheTupleFunctionSigma k)) m μ)
    (heq : ∀ᵐ ω ∂μ, ∀ x i, G ω x i = f ω x i) :
    Indep (MeasurableSpace.comap G inferInstance) m μ := by
  let j : C(ℝ, Fin k → ℝ) → (ℝ → Fin k → ℝ) := fun g x i => g x i
  let : MeasurableSpace (ℝ → Fin k → ℝ) := sheTupleFunctionSigma k
  let : MeasurableSpace Ω := m
  have hinj : Function.Injective j := by
    intro g h he
    ext x i
    exact congrFun (congrFun he x) i
  have hj : MeasurableEmbedding j := by
    refine ⟨hinj, ?_, ?_⟩
    · intro s hs
      exact hs
    · intro s hs
      change MeasurableSet (j ⁻¹' (j '' s))
      rwa [hinj.preimage_image]
  -- Replace the original tuple by the almost surely equal embedded realization.
  have hf' : IndepFun f (id : Ω → Ω) μ := by
    simpa only [IndepFun, Kernel.IndepFun, Indep, MeasurableSpace.comap_id] using hf
  have heq' : f =ᵐ[μ] (j ∘ G) := by
    filter_upwards [heq] with ω hω
    funext x i
    exact (hω x i).symm
  have hjG := hf'.congr heq' (Filter.Eventually.of_forall fun _ => rfl)
  -- The inverse of the continuous-path embedding recovers the same realization.
  have hout := hjG.comp hj.measurable_invFun measurable_id
  have hleft : hj.invFun ∘ (j ∘ G) = G := by
    funext ω
    exact hj.leftInverse_invFun (G ω)
  rw [hleft] at hout
  simpa only [IndepFun, Kernel.IndepFun, Indep, MeasurableSpace.comap_id, Function.id_comp] using hout

/-- H `thm:SHE_Buse_unique`: a constant sequence of path laws equals the
law of its almost sure limit. This uses uniqueness of weak limits. -/
theorem identDistrib_of_constant_laws_ae_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {k : ℕ} (X : Ω → C(ℝ, Fin k → ℝ)) (V : ℕ → Ω' → C(ℝ, Fin k → ℝ))
    (L : Ω' → C(ℝ, Fin k → ℝ))
    (hV : ∀ n, AEMeasurable (V n) ν)
    (hconv : ∀ᵐ ω ∂ν, Filter.Tendsto (fun n => V n ω) Filter.atTop (nhds (L ω)))
    (hlaw : ∀ n, IdentDistrib X (V n) μ ν) : IdentDistrib X L μ ν := by
  have hL : AEMeasurable L ν := aemeasurable_of_tendsto_metrizable_ae Filter.atTop hV hconv
  -- The almost sure limit induces a weak limit of the path laws.
  have hweak := tendstoInDistribution_of_ae_tendsto hV hL hconv
  have hconstant : TendstoInDistribution V Filter.atTop X (fun _ => ν) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun n => (hlaw 0).symm.trans (hlaw n)) (hlaw 0).symm
  exact ⟨(hlaw 0).aemeasurable_fst, hL,
    (tendstoInDistribution_unique V hweak hconstant).symm⟩

end KPZHorizon

end
