module

public import PathLaws.DirectedLandscape.Reading.Definitions
public import PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
public import PathLaws.Frozen.DL.Headline.AirySheetMetricComposition
public import PathLaws.Frozen.DL.Headline.DirectedLandscapeExistsUnique

/-! # Equivalence with the three sealed directed landscape results

The Wiener characterization identifies the input of the Brownian melon. A finite shift
of the level index removes the deterministic offset from the passage identity.
The preliminary sheet formula determines its continuous extension pointwise.
The remaining changes use subtype witnesses and definitional equality.

Dauvergne, Ortmann and Virág, *The directed landscape*, arXiv:1812.00309, June 2021 source.
Index n stands for n + 1 rows. The domain ℝ⁴↑ stores the spatial pair first.

| Paper | Transfer |
| --- | --- |
| Theorem 1.3 | exists_unique_airy_sheet_and_coupling |
| §1 and Proposition 9.2, composition | exists_metric_composition |
| Theorem 10.9 | exists_unique_directed_landscape |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace PathLaws.DirectedLandscape.Reading.Transfer

open PathLaws.DL

/-! ## Ordered last passage and the Brownian melon -/

example : TimeInterval = PathLaws.DL.TimeInterval := rfl
example : RowProfiles = PathLaws.DL.RowProfiles := rfl
example : jumpSimplex = PathLaws.DL.jumpSimplex := rfl
example : withEndpoints = PathLaws.Simplex.withEndpoints (α := ℝ) := rfl
example : @pathLength = @PathLaws.DL.pathLength := rfl
example : @lastPassage = @PathLaws.DL.lastPassage := rfl
example : minimumGap = fun f g => ⟨runningGapMinimum f g, continuous_runningGapMinimum f g⟩ :=
  rfl
example : upperPath = adjacentPitmanFirst := rfl
example : lowerPath = adjacentPitmanSecond := rfl
example : @adjacentTransform = @pitmanStep := rfl

/-- E:red-decomp in pitmanSweep uses the same descending indices. -/
private theorem descendingSweep_eq (n : ℕ) : descendingSweep n = pitmanSweep n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [descendingSweep, pitmanSweep, ih]

/-- E:red-decomp gives the same triangular word as pitmanCanonicalWord. -/
private theorem reversalWord_eq (n : ℕ) : reversalWord n = pitmanCanonicalWord n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [reversalWord, pitmanCanonicalWord, ih, descendingSweep_eq]

/-- E:red-decomp applies the same word to the same paths as pitmanCanonicalAction. -/
private theorem melon_eq (n : ℕ) :
    melon (n := n) = pitmanCanonicalAction (n := n) := by
  unfold melon
  rw [reversalWord_eq]
  rfl

example : heightScale = rescaledMelonScale := rfl
example : endTime = rescaledMelonTime := rfl
example : rescaledRow = rescaledBrownianMelonRow := rfl

/-- The product of independent Wiener rows is pushed through the same melon and scaling
as in rescaledBrownianMelonLaw for T:airy-line. -/
private theorem rescaledMelonLaw_eq :
    rescaledMelonLaw standardWienerPathLaw = rescaledBrownianMelonLaw := by
  funext N
  unfold rescaledMelonLaw melonLaw
  rw [melon_eq]
  rfl

/-- T:airy-line. The Wiener coordinate characterization singles out standardWienerPathLaw. -/
private theorem ensembleLaw_iff (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) :
    IsParabolicAiryLineEnsembleLaw P ↔ Draft.IsParabolicAiryLineEnsembleLaw P := by
  constructor
  · rintro ⟨W, hW, Q, hQ, hlim⟩
    -- The Brownian characterization fixes the input for every size at once.
    have h : W = standardWienerPathLaw :=
      PathLaws.existsUnique_isBrownianReal_eval.unique hW standardWienerPathLaw_isBrownian
    subst W
    refine ⟨Q, fun n => ?_, hlim⟩
    rw [rescaledMelonLaw_eq] at hQ
    exact hQ n
  · rintro ⟨Q, hQ, hlim⟩
    refine ⟨standardWienerPathLaw, standardWienerPathLaw_isBrownian, Q, fun n => ?_, hlim⟩
    rw [rescaledMelonLaw_eq]
    exact hQ n

/-! ## The Airy sheet -/

example : diagonalShift = airySheet_diagonalShift := rfl
example : descendingRows = airySheetDescendingRows := rfl

/-- D:airy-sheet (ii). Changing the starting index by the deterministic offset only
removes a finite prefix. At each shifted index both endpoint guards are available. -/
private theorem passageDifference_iff (A : ℕ → C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ))
    (x : Ioi (0 : ℚ)) (y z : ℚ) :
    HasPassageDifference A S x y z ↔
      ∀ᶠ j : ℕ in atTop, airySheetOffsetDifference x.val y z
        (by exact_mod_cast x.property) j A = S (x.val, z) - S (x.val, y) := by
  have hx : 0 < (x.val : ℝ) := by exact_mod_cast x.property
  let m := airySheetLevelOffset x.val y z hx
  constructor
  · intro h
    -- Pull the eventual identity back along j ↦ m + j.
    obtain ⟨K, hK⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨K, fun j hj => ?_⟩
    obtain ⟨_, _, heq⟩ := hK (m + j) (hj.trans (Nat.le_add_left _ _))
    exact heq
  · intro h
    -- Every k ≥ m + K is of the form m + j with j ≥ K.
    obtain ⟨K, hK⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨m + K, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hvalid := airySheetLevelOffset_valid x.val y z hx j
    exact ⟨hvalid.1, hvalid.2, hK j (Nat.le_of_add_le_add_left hk)⟩

/-- D:airy-sheet. The first marginal of the joint law is exactly the line law in the
sealed characterization. All rational differences use one common full-measure event. -/
private theorem sheet_iff (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) :
    IsAirySheet σ ↔ Draft.IsAirySheet σ := by
  constructor
  · rintro ⟨hshift, π, hA, hS, hπ⟩
    refine ⟨π.map Prod.fst, (ensembleLaw_iff _).mp hA, hshift, π, rfl, hS, ?_⟩
    filter_upwards [hπ] with w hw
    exact ⟨hw.1, fun p => (passageDifference_iff _ _ _ _ _).mp (hw.2 p.1 p.2.1 p.2.2)⟩
  · rintro ⟨P, hP, hshift, π, rfl, hS, hπ⟩
    refine ⟨hshift, π, (ensembleLaw_iff _).mpr hP, hS, ?_⟩
    filter_upwards [hπ] with w hw
    exact ⟨hw.1, fun x y z => (passageDifference_iff _ _ x y z).mpr (hw.2 (x, y, z))⟩

/-! ## The Brownian coupling -/

example : @IsTwoSidedBrownian = @PathLaws.IsTwoSidedBrownianReal := rfl
example : CouplingSpace = Draft.AirySheetCouplingSpace := rfl
example : startTime = airySheetPhysicalStart := rfl
example : @HasSheetExpansion = @Draft.airySheetCouplingIdentity := rfl

/-- The formula of §8 with the T:intro-sheet centering determines the preliminary sheet
on the entire plane, including the collapsed intervals of preliminarySheetInterval. -/
private theorem preliminarySheet_iff {n : ℕ} (B : RowProfiles n) (F : C(ℝ × ℝ, ℝ)) :
    IsPreliminarySheet B F ↔ F = preliminaryAirySheet B := by
  constructor
  · intro h
    -- The two fields agree at every pair by their common last passage formula.
    ext p
    exact h p.1 p.2
  · rintro rfl
    intro x y
    rfl

/-- E:super-exp. A base in (1,∞) bundles the real base with its strict lower bound. -/
private theorem smallErrors_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (o : ℕ → Ω → C(ℝ × ℝ, ℝ)) :
    AreAsymptoticallySmall μ o ↔ Draft.AirySheetErrorsAsymptoticallySmall μ o := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun K hK => ?_⟩
    obtain ⟨a, ha⟩ := h K hK
    exact ⟨a.val, a.property, ha⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun K hK => ?_⟩
    obtain ⟨a, ha, hweight⟩ := h K hK
    exact ⟨⟨a, ha⟩, hweight⟩

/-! ## Metric composition and the landscape -/

example : sheetLawOfScale = Draft.airySheetLawOfScale := rfl
example : IsMetricComposition = Draft.IsAirySheetMetricComposition := rfl
example : LandscapeDomain = Draft.DirectedLandscapeDomain := rfl
example : landscapePoint = continuumMetricPoint := rfl
example : increment = continuumLandscapeSlab := rfl

/-- D:directed-landscape. Keep the increment clauses and simultaneous maximum as given,
and identify the unit sheet by D:airy-sheet. -/
private theorem landscape_iff (P : ProbabilityMeasure C(ℝ⁴↑, ℝ)) :
    IsDirectedLandscapeLaw P ↔ Draft.IsDirectedLandscapeLaw P := by
  unfold IsDirectedLandscapeLaw Draft.IsDirectedLandscapeLaw
  exact exists_congr fun σ => and_congr (sheet_iff σ) Iff.rfl

/-! ## The three headline results -/

/-- Theorem 1.3 via `PathLaws.DL.Draft.airySheet_exists_unique_and_coupling`.
The preliminary field is the continuous map fixed by the ordered endpoint convention. -/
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
          AreAsymptoticallySmall π.toMeasure (fun n w => F n w - w.1) := by
  -- Use the same law, coupling and Brownian rows at each size.
  obtain ⟨σ, hσ, huniq, π, hπ, hrows, hexp, herr⟩ :=
    Draft.airySheet_exists_unique_and_coupling
  refine ⟨σ, (sheet_iff σ).mpr hσ, fun τ hτ => huniq τ ((sheet_iff τ).mp hτ),
    π, hπ, hrows, fun n w => preliminaryAirySheet (w.2 n), ?_, hexp, ?_⟩
  · exact fun _ _ => (preliminarySheet_iff _ _).mpr rfl
  · exact (smallErrors_iff _ _).mpr herr

/-- Proposition 9.2, `E:stable-st`, via `PathLaws.DL.Draft.airySheet_metricComposition`.
The composition witness and the joint almost sure event are the original ones. -/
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
  Draft.airySheet_metricComposition μ σ ((sheet_iff σ).mp hσ) s t hs ht S T hS hT hSlaw hTlaw hind

/-- Theorem 10.9 via `PathLaws.DL.Draft.directedLandscape_exists_unique`.
Existence and uniqueness both transfer through the same characterization. -/
theorem exists_unique_directed_landscape :
    ∃! P : ProbabilityMeasure C(ℝ⁴↑, ℝ), IsDirectedLandscapeLaw P := by
  -- Apply both directions of the characterization on the common path space.
  obtain ⟨P, hP, huniq⟩ := Draft.directedLandscape_exists_unique
  exact ⟨P, (landscape_iff P).mpr hP, fun Q hQ => huniq Q ((landscape_iff Q).mp hQ)⟩

end PathLaws.DirectedLandscape.Reading.Transfer

end
