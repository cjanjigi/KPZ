module

public import KPZHorizon.SHE.GreenLaw
public import PathLaws.Frozen.KS.GreenSymmetries.ShearedGreen

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace PathLaws.KS.ShearAux
/-- Finite evaluation laws determine the continuous law; see `PathLaws.identDistrib_continuous_of_fin_eval`. -/
theorem law_of_finite_evaluations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)}
    (h : ∀ n (p : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples),
      IdentDistrib (fun ω i => F ω (p i)) (fun ω i => G ω (p i)) P P) :
    IdentDistrib F G P P := KPZHorizon.GreenLaw.law_of_finite_evaluations h

/-- Transfer a law across almost-everywhere equal representatives; see `IdentDistrib.of_ae_eq`. -/
theorem law_congr {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {f g f' g' : Ω → A} (h : IdentDistrib f g P P)
    (hf : f' =ᵐ[P] f) (hg : g' =ᵐ[P] g) : IdentDistrib f' g' P P := KPZHorizon.GreenLaw.law_congr h hf hg

/-- Restore the heat factor in the chaos representation; see `KPZHorizon.GreenLaw.chaos_expansion`. -/
theorem green_vector_representation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : GreensCDRP.NormalizedGreenField Ω}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hrep : ∀ (s x t y β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, x, t, y), h⟩, β)) =ᵐ[P]
        fun ω => 1 + V β s x t y ω)
    (n : ℕ) (p : Fin n → ↥GreensCDRP.strictTimeOrderedQuadruples) (b : Fin n → ℝ) :
    (fun ω i => GreensCDRP.sheGreen (Z ω) (b i) (p i)) =ᵐ[P]
      fun ω i => GreensCDRP.heat ((p i).1.2.2.1 - (p i).1.1)
        ((p i).1.2.2.2 - (p i).1.2.1) *
        (1 + V (b i) (p i).1.1 (p i).1.2.1 (p i).1.2.2.1 (p i).1.2.2.2 ω) := KPZHorizon.GreenLaw.green_vector_representation hrep n p b

end PathLaws.KS.ShearAux

end
