module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.NegativeSurvival
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedEventWeight
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedAnnealedMass
public import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The KS-E42 annealed event mass for S, `eq:limphi`, lines 1816–1823, is independent of the
conull carrier and the certified realization of `eq:Qdef`. -/
theorem partitionWeightedAnnealedMass_eq_provider {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {hW : IsWhiteNoise P W}
    {Z : Ω → NormalizedGreenFunction} {hZ : IsNormalizedGreenField P W Z}
    {θ : ℝ} {t : Ioi (0 : ℝ)} {x : ℝ} (Q R : TiltedPolymerFamily P W hW Z hZ θ t x)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A})
    (hQ : Integrable (partitionWeightedEventWeight Q A) (P.comap (Subtype.val : Q.E → Ω)))
    (hR : Integrable (partitionWeightedEventWeight R A) (P.comap (Subtype.val : R.E → Ω))) :
    partitionWeightedAnnealedMass Q A hQ = partitionWeightedAnnealedMass R A hR := by
  classical
  let f (S : TiltedPolymerFamily P W hW Z hZ θ t x) (ω : Ω) :=
    if h : ω ∈ S.E then partitionWeightedEventWeight S A ⟨ω, h⟩ else 0
  -- Include each carrier into the ambient space, where its restriction is conull.
  have hLift (S : TiltedPolymerFamily P W hW Z hZ θ t x)
      (h : Integrable (partitionWeightedEventWeight S A) (P.comap (Subtype.val : S.E → Ω))) :
      partitionWeightedAnnealedMass S A h = ∫ ω, f S ω ∂P := by
    calc
      _ = ∫ ω : S.E, f S ω ∂(P.comap (Subtype.val : S.E → Ω)) :=
        integral_congr_ae (Eventually.of_forall fun ω => by simp [f, ω.2])
      _ = ∫ ω in S.E, f S ω ∂P := integral_subtype_comap S.hE _
      _ = _ := by rw [Measure.restrict_eq_self_of_ae_mem S.hEae]
  rw [hLift Q hQ, hLift R hR]
  -- On the intersection the denominator is the same integral, and the laws agree.
  apply integral_congr_ae
  filter_upwards [Q.hEae, R.hEae] with ω hωQ hωR
  have h := eq_of_isTiltedPolymer (Z ω) θ t x (Q.hD ⟨ω, hωQ⟩) (Q.hDpos ⟨ω, hωQ⟩)
    (Q.Q ⟨ω, hωQ⟩) (R.Q ⟨ω, hωR⟩) (Q.hQ ⟨ω, hωQ⟩) (R.hQ ⟨ω, hωR⟩)
  simp only [f, dite_eq_left hωQ, dite_eq_left hωR, partitionWeightedEventWeight, h]

end PathLaws.KS

end
