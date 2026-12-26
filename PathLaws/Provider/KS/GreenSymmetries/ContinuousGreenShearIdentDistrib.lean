module

public import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenShearIdentDistribAux

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory Filter ShearAux

/-- The weighted shear preserves the law of the whole strict-time Green field
(Dunlap–Sørensen, `prop:invariances`, `eq:Z_shear`, lines 984–999).

Route: the paper does not prove this law; it cites Alberts–Janjigian–Rassoul-Agha–
Seppäläinen (2022), Lemma 3.1. Here the law is derived from a covariance statement.
The law of a continuous field is determined by its finite-dimensional laws
(`law_of_finite_evaluations`); each finite-dimensional law is identified through the
chaos representation of the normalized field and the sealed chaos shear covariance
`GreensCDRP.normalized_chaos_shear_joint_identDistrib`, which carries the exponential
weight. This replaces the canonical-model transfer named in the frozen outline, as the
controller clarification in
`campaigns/kpz-shocks/approvals/2026-12-22-author-green-symmetries-freeze.md` allows. -/
theorem continuousGreen_shear_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (r ν : ℝ) :
    IdentDistrib (fun ω => shearedGreen (Z ω) r ν) (fun ω => continuousGreen (Z ω)) P P := by
  obtain ⟨I, hI, V, hV, hrep⟩ := hZ.exists_chaosFamily
  apply law_of_finite_evaluations
  intro n p
  let q : Fin n → ↥strictTimeOrderedQuadruples := fun i =>
    ⟨((p i).1.1, (p i).1.2.1 + ν * ((p i).1.1 - r),
      (p i).1.2.2.1, (p i).1.2.2.2 + ν * ((p i).1.2.2.1 - r)), (p i).2⟩
  -- Apply the joint chaos shear law at all evaluation points simultaneously.
  have hd := (normalized_chaos_shear_joint_identDistrib P W I n
    (fun i => (p i).1.1) (fun i => (p i).1.2.1)
    (fun i => (p i).1.2.2.1) (fun i => (p i).1.2.2.2) (fun _ => 1) r ν
    (fun i => V 1 (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2)
    (fun i => V 1 (q i).1.1 (q i).1.2.1 (q i).1.2.2.1 (q i).1.2.2.2)
    hW (fun k _ => hI k) (fun i => (p i).2)
    (fun i => hV _ _ _ _ _ (p i).2.le)
    (fun i => hV _ _ _ _ _ (q i).2.le)).2
  -- Restore the heat factors and the shear weight in each coordinate.
  apply law_congr hd
  · filter_upwards [green_vector_representation hrep n q (fun _ => 1)] with ω hω
    funext i
    have hi := congrFun hω i
    exact congrArg (Real.exp (ν * ((p i).1.2.2.2 - (p i).1.2.1) +
      ν ^ 2 * ((p i).1.2.2.1 - (p i).1.1) / 2) * ·) hi
  · exact green_vector_representation hrep n p (fun _ => 1)

end PathLaws.KS

end
