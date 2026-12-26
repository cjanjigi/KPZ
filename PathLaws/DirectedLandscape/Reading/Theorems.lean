module

public import PathLaws.DirectedLandscape.Reading.Definitions
public import PathLaws.DirectedLandscape.Reading.Equivalence

/-! # The Airy sheet and the directed landscape

Dauvergne, Ortmann and Virág, *The directed landscape*, arXiv:1812.00309, June 2021 source.
The three results cover the core construction approved on 2026-12-11.
Source labels and numbers refer to the June TeX file.
ℕ starts at zero. At index n there are N = n + 1 rows. For ℝ⁴↑ the two positions precede
the two times. Uniqueness always means uniqueness of the probability law.

| Paper | Lean |
| --- | --- |
| Theorem 1.3, Proposition 8.2, Theorem 8.3 | exists_unique_airy_sheet_and_coupling |
| §1, composition in Proposition 9.2 | exists_metric_composition |
| Definition 1.4, Theorem 10.9 | exists_unique_directed_landscape |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DirectedLandscape.Reading

/-- Theorem 1.3 (`T:intro-sheet`), combining Proposition 8.2 and Theorem 8.3 (`E:super-exp`).
The Airy sheet exists and has a unique law. One coupling carries S and all the Brownian
environments. At each size N = n + 1 the rows are independent. The preliminary sheet F n
is fixed pointwise by §8 with the factor 2 from Theorem 1.3 and the DL-ERRATA extension.
The errors F n − S have compact exponential moments tending to one as in Theorem 8.3.
The common coupling and eventual integrability follow the 2026-12-16 coupling ruling. -/
theorem exists_unique_airy_sheet_and_coupling :
    ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧
      (∀ τ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet τ → τ = σ) ∧
      ∃ π : ProbabilityMeasure CouplingSpace,
        π.map Prod.fst = σ ∧
        (∀ n, (∀ i : Fin (n + 1),
          IsTwoSidedBrownian (fun w => w.2 n i) π.toMeasure) ∧
          iIndepFun (fun (i : Fin (n + 1)) w => w.2 n i) π.toMeasure) ∧
        ∃ F : ℕ → CouplingSpace → C(ℝ × ℝ, ℝ),
          (∀ n w, IsPreliminarySheet (w.2 n) (F n w)) ∧
          (∀ᵐ w ∂π.toMeasure, ∀ n, HasSheetExpansion (w.2 n) w.1 (F n w - w.1)) ∧
          AreAsymptoticallySmall π.toMeasure (fun n w => F n w - w.1) :=
  Transfer.exists_unique_airy_sheet_and_coupling

/-- §1 metric composition and the first conclusion of Proposition 9.2 (`E:stable-st`).
For independent sheets of positive scales s and t, there is a measurable sheet on the
same space at scale r with r³ = s³ + t³. Almost surely, for all x and z at once, its value
at (x,z) is the attained maximum over y of S(x,y) + T(y,z). -/
theorem exists_metric_composition {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (S T : Ω → C(ℝ × ℝ, ℝ)) (hS : Measurable S) (hT : Measurable T)
    (hSlaw : μ.toMeasure.map S = sheetLawOfScale σ s hs)
    (hTlaw : μ.toMeasure.map T = sheetLawOfScale σ t ht)
    (hind : IndepFun S T μ.toMeasure) :
    ∃ (r : ℝ) (hr : 0 < r), r ^ 3 = s ^ 3 + t ^ 3 ∧
      ∃ Q : Ω → C(ℝ × ℝ, ℝ), Measurable Q ∧
        μ.toMeasure.map Q = sheetLawOfScale σ r hr ∧
        ∀ᵐ ω ∂μ.toMeasure, IsMetricComposition (S ω) (T ω) (Q ω) :=
  Transfer.exists_metric_composition μ σ hσ s t hs ht S T hS hT hSlaw hTlaw hind

/-- Theorem 10.9 (`T:landscape-r4`) for Definitions 1.4 and 10.1.
On the strict time domain there exists exactly one law on continuous functions with
scaled Airy sheet increments, independence on disjoint intervals and metric composition. -/
theorem exists_unique_directed_landscape :
    ∃! P : ProbabilityMeasure C(ℝ⁴↑, ℝ), IsDirectedLandscapeLaw P :=
  Transfer.exists_unique_directed_landscape

end PathLaws.DirectedLandscape.Reading

end
