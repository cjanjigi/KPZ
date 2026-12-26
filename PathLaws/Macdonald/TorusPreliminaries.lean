module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import PathLaws.Macdonald.Defs
public import PathLaws.Macdonald.QPochhammer
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology

noncomputable section

namespace PathLaws.Macdonald
open KPZErgodicity.GridTail

local notation "Θ" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

namespace OpenMathHelpers

/-- Scalar multiples can be taken outside a finite product measure. -/
private lemma torus_pi_smul (n : ℕ) (μ : Measure Θ) (c : ENNReal)
    [SigmaFinite μ] [SigmaFinite (c • μ)] :
    Measure.pi (fun _ : Fin n => c • μ) =
      c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => c • μ) (fun s hs => ?_)
  calc
    (c ^ n • Measure.pi (fun _ : Fin n => μ)) (Set.pi Set.univ s) =
        c ^ n * Measure.pi (fun _ : Fin n => μ) (Set.pi Set.univ s) := by
      rw [Measure.smul_apply, smul_eq_mul]
    _ = c ^ n * ∏ i, μ (s i) := by
      simp [Measure.pi_pi]
    _ = ∏ i, (c • μ) (s i) := by
      simp [Measure.smul_apply, Finset.prod_mul_distrib]

/-- The angle parametrization pushes the Lebesgue measure on the fundamental
box to the indicated scalar multiple of product Haar measure. -/
private lemma torus_angleBox_measurePreserving (N : ℕ) :
    MeasurePreserving
      (fun θ : Fin (N + 1) → ℝ => fun j => (θ j : Θ))
      ((volume : Measure (Fin (N + 1) → ℝ)).restrict (qPlancherelTorus N))
      ((ENNReal.ofReal (2 * Real.pi)) ^ (N + 1) •
        Measure.pi (fun _ : Fin (N + 1) =>
          AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  -- Product Lebesgue measure on the closed angle box is the product of restrictions.
  have hboxIcc :
      (volume : Measure (Fin (N + 1) → ℝ)).restrict (qPlancherelTorus N) =
        Measure.pi (fun _ : Fin (N + 1) =>
          (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rw [qPlancherelTorus]
    change
      (Measure.pi (fun _ : Fin (N + 1) => (volume : Measure ℝ))).restrict
        (Set.pi Set.univ (fun _ : Fin (N + 1) =>
          Set.Icc (-Real.pi) Real.pi)) =
        Measure.pi (fun _ : Fin (N + 1) =>
          (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi))
    exact Measure.restrict_pi_pi (μ := fun _ : Fin (N + 1) => (volume : Measure ℝ)) _
  -- The endpoint has zero Lebesgue measure.
  have hrestrict :
      (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) =
        (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi) :=
    MeasureTheory.restrict_Ioc_eq_restrict_Icc.symm
  have hbox :
      (volume : Measure (Fin (N + 1) → ℝ)).restrict (qPlancherelTorus N) =
        Measure.pi (fun _ : Fin (N + 1) =>
          (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    calc
      (volume : Measure (Fin (N + 1) → ℝ)).restrict (qPlancherelTorus N) =
          Measure.pi (fun _ : Fin (N + 1) =>
            (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := hboxIcc
      _ = Measure.pi (fun _ : Fin (N + 1) =>
            (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := by
        apply congrArg (fun ν : Fin (N + 1) → Measure ℝ => Measure.pi ν)
        funext i
        exact hrestrict
  -- The quotient map sends each fundamental interval to scaled Haar measure.
  have hone :
      MeasurePreserving (fun x : ℝ => (x : Θ))
        ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
        (ENNReal.ofReal (2 * Real.pi) •
          AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
    have hmk := AddCircle.measurePreserving_mk (T := 2 * Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi)] at hmk
    exact hmk
  have hθ : Continuous (fun θ : Fin (N + 1) → ℝ => fun j => (θ j : Θ)) :=
    continuous_pi fun j =>
      continuous_quotient_mk'.comp (continuous_apply j)
  have hmeas :
      Measurable (fun θ : Fin (N + 1) → ℝ => fun j => (θ j : Θ)) :=
    hθ.measurable
  let : IsFiniteMeasure
      (ENNReal.ofReal (2 * Real.pi) •
        AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    { measure_univ_lt_top := by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _) }
  -- Take the product of the one-dimensional quotient maps.
  have hpi := (measurePreserving_pi _ _ (fun _ : Fin (N + 1) => hone)).map_eq
  refine ⟨hmeas, ?_⟩
  rw [hbox]
  calc
    Measure.map (fun θ : Fin (N + 1) → ℝ => fun j => (θ j : Θ))
        (Measure.pi (fun _ : Fin (N + 1) =>
          (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))) =
        Measure.pi (fun _ : Fin (N + 1) =>
          ENNReal.ofReal (2 * Real.pi) •
            AddCircle.haarAddCircle (T := 2 * Real.pi)) := hpi
    _ = (ENNReal.ofReal (2 * Real.pi)) ^ (N + 1) •
        Measure.pi (fun _ : Fin (N + 1) =>
          AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      torus_pi_smul (N + 1)
        (AddCircle.haarAddCircle (T := 2 * Real.pi))
        (ENNReal.ofReal (2 * Real.pi))

end OpenMathHelpers

/-- The angle-box change of variables for normalized product Haar measure in
Borodin–Corwin `torusSec`, with the full angle volume. -/
theorem integral_torus_eq_haar (N : ℕ) (F : (Fin (N + 1) → Θ) → ℂ) (hF : Continuous F) :
    let G := fun θ : Fin (N + 1) → ℝ => F (fun j => (θ j : Θ))
    let μ := Measure.pi (fun _ : Fin (N + 1) => AddCircle.haarAddCircle (T := 2 * Real.pi))
    IntegrableOn G (qPlancherelTorus N) ∧ Integrable F μ ∧
      (∫ θ in qPlancherelTorus N, G θ) =
        (2 * (Real.pi : ℂ)) ^ (N + 1) * (∫ θ, F θ ∂μ) := by
  dsimp only
  have hθ : Continuous (fun θ : Fin (N + 1) → ℝ => fun j => (θ j : Θ)) :=
    continuous_pi fun j =>
      continuous_quotient_mk'.comp (continuous_apply j)
  have hG : Continuous (fun θ : Fin (N + 1) → ℝ => F (fun j => (θ j : Θ))) :=
    hF.comp hθ
  have hcompact : IsCompact (qPlancherelTorus N) := by
    rw [qPlancherelTorus]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hFi :
      Integrable F
        (Measure.pi (fun _ : Fin (N + 1) =>
          AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
    rw [← integrableOn_univ]
    exact hF.continuousOn.integrableOn_compact isCompact_univ
  refine ⟨hG.continuousOn.integrableOn_compact hcompact, hFi, ?_⟩
  have hmp := OpenMathHelpers.torus_angleBox_measurePreserving N
  calc
    (∫ θ in qPlancherelTorus N, F (fun j => (θ j : Θ))) =
        ∫ y, F y ∂((ENNReal.ofReal (2 * Real.pi)) ^ (N + 1) •
          Measure.pi (fun _ : Fin (N + 1) =>
            AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        hF.aestronglyMeasurable).symm
    _ = ((ENNReal.ofReal (2 * Real.pi)) ^ (N + 1)).toReal •
        ∫ y, F y ∂Measure.pi (fun _ : Fin (N + 1) =>
          AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
      rw [integral_smul_measure]
    _ = (2 * (Real.pi : ℂ)) ^ (N + 1) *
        ∫ y, F y ∂Measure.pi (fun _ : Fin (N + 1) =>
          AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.two_pi_pos.le]
      simp [Complex.real_smul]

private lemma star_tprod_nat_helper (f : ℕ → ℂ) :
    star (∏' k, f k) = ∏' k, star (f k) := by
  exact Function.LeftInverse.map_tprod (g := starRingEnd ℂ) f continuous_star continuous_star (fun z => star_star z)

/-- Conjugation commutes with the infinite q-Pochhammer product in Borodin–Corwin
`qSec` for real base `q`. This gives the conjugate factors of the weight in `torusSec`. -/
theorem star_qPochhammerInf (q : QParameter) (z : ℂ) :
    star (qPochhammerInf q z) = qPochhammerInf q (star z) := by
  unfold qPochhammerInf
  rw [star_tprod_nat_helper]
  apply tprod_congr
  intro k
  simp

namespace OpenMathHelpers

private lemma norm_torusPoint_helper {N : ℕ} (θ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    ‖torusPoint θ j‖ = 1 := by
  simp [torusPoint, Complex.norm_exp]

private lemma star_torusPoint_div_helper {N : ℕ} (θ : Fin (N + 1) → ℝ)
    (j k : Fin (N + 1)) :
    star (torusPoint θ j / torusPoint θ k) = torusPoint θ k / torusPoint θ j := by
  have hj : star (torusPoint θ j) = (torusPoint θ j)⁻¹ :=
    (Complex.inv_eq_conj (norm_torusPoint_helper θ j)).symm
  have hk : star (torusPoint θ k) = (torusPoint θ k)⁻¹ :=
    (Complex.inv_eq_conj (norm_torusPoint_helper θ k)).symm
  change (starRingEnd ℂ) (torusPoint θ j / torusPoint θ k) = _
  rw [map_div₀]
  change star (torusPoint θ j) / star (torusPoint θ k) = _
  rw [hj, hk]
  simp [div_eq_mul_inv, mul_comm]

private lemma ordered_product_norm_sq_helper (n : ℕ) (P : Fin n → Fin n → ℂ)
    (hP : ∀ j k, P k j = star (P j k)) :
    (∏ j, ∏ k ∈ Finset.univ.erase j, P j k) =
      ((‖∏ j, ∏ k ∈ Finset.univ.filter (j < ·), P j k‖ ^ 2 : ℝ) : ℂ) := by
  have herase :
      (∏ j, ∏ k ∈ Finset.univ.erase j, P j k) =
        ∏ j, ∏ k ∈ Finset.univ.filter (j ≠ ·), P j k := by
    apply Finset.prod_congr rfl
    intro j hj
    apply Finset.prod_congr
    · ext k
      simp [ne_comm]
    · intro k hk
      rfl
  rw [herase]
  simp only [Finset.prod_filter]
  let A : ℂ := ∏ j : Fin n, ∏ k : Fin n, if j < k then P j k else 1
  let B : ℂ := ∏ j : Fin n, ∏ k : Fin n, if k < j then P j k else 1
  change (∏ j : Fin n, ∏ k : Fin n, if j ≠ k then P j k else 1) =
    ((‖A‖ ^ 2 : ℝ) : ℂ)
  -- Split the ordered pairs into the two orientations of each pair.
  have hAB :
      (∏ j : Fin n, ∏ k : Fin n, if j ≠ k then P j k else 1) = A * B := by
    dsimp [A, B]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    rcases lt_trichotomy j k with h | h | h
    · have hkj : ¬ k < j := not_lt_of_ge h.le
      simp [h, hkj, h.ne]
    · subst k
      simp
    · have hjk : ¬ j < k := not_lt_of_ge h.le
      simp [h, hjk, h.ne']
  -- Reversing indices identifies the second product with the conjugate.
  have hB : B = star A := by
    calc
      B = ∏ j : Fin n, ∏ k : Fin n, if j < k then P k j else 1 := by
        dsimp [B]
        rw [Finset.prod_comm]
      _ = ∏ j : Fin n, ∏ k : Fin n, if j < k then star (P j k) else 1 := by
        apply Finset.prod_congr rfl
        intro j hj
        apply Finset.prod_congr rfl
        intro k hk
        by_cases h : j < k
        · simpa [h] using hP j k
        · simp [h]
      _ = ∏ j : Fin n, ∏ k : Fin n, star (if j < k then P j k else 1) := by
        apply Finset.prod_congr rfl
        intro j hj
        apply Finset.prod_congr rfl
        intro k hk
        by_cases h : j < k <;> simp [h]
      _ = star A := by
        dsimp [A]
        simp only [map_prod]
  calc
    (∏ j : Fin n, ∏ k : Fin n, if j ≠ k then P j k else 1) = A * B := hAB
    _ = A * star A := by rw [hB]
    _ = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj A

end OpenMathHelpers

/-- The Borodin–Corwin `Qlemma` weight as a squared norm, derived by pairing
conjugate factors of the unit-circle ratios. -/
theorem qWhittaker_torus_weight_eq (N : ℕ) (q : QParameter) (θ : Fin (N + 1) → ℝ) :
    macdonaldTorusWeight N q zeroT θ =
      ((‖∏ j, ∏ k ∈ Finset.univ.filter (j < ·),
        qPochhammerInf q (torusPoint θ j / torusPoint θ k)‖ ^ 2 : ℝ) : ℂ) := by
  have hP : ∀ j k : Fin (N + 1),
      qPochhammerInf q (torusPoint θ k / torusPoint θ j) =
        star (qPochhammerInf q (torusPoint θ j / torusPoint θ k)) := by
    intro j k
    rw [star_qPochhammerInf, OpenMathHelpers.star_torusPoint_div_helper]
  have hzero : macdonaldTorusWeight N q zeroT θ =
      ∏ j, ∏ k ∈ Finset.univ.erase j,
        qPochhammerInf q (torusPoint θ j / torusPoint θ k) := by
    simp [macdonaldTorusWeight, zeroT, qPochhammerInf_zero]
  rw [hzero]
  exact
    (OpenMathHelpers.ordered_product_norm_sq_helper (N + 1)
      (fun j k => qPochhammerInf q (torusPoint θ j / torusPoint θ k)) hP)

/-- The weighted product of continuous functions in Borodin–Corwin `torusSec`
is integrable on the compact angle box. -/
theorem integrableOn_torusPairIntegrand (N : ℕ) (q : QParameter) (t : TParameter)
    {f g : (Fin (N + 1) → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (torusPairIntegrand N q t f g) (qPlancherelTorus N) := by
  have hz (j : Fin (N + 1)) : Continuous (fun θ : Fin (N + 1) → ℝ => torusPoint θ j) := by
    unfold torusPoint
    fun_prop
  have hratio (j k : Fin (N + 1)) : Continuous (fun θ : Fin (N + 1) → ℝ =>
      torusPoint θ j / torusPoint θ k) :=
    (hz j).div (hz k) (fun θ => Complex.exp_ne_zero _)
  -- The denominator arguments have norm t < 1 on the unit circles.
  have hden (j k : Fin (N + 1)) (θ : Fin (N + 1) → ℝ) :
      qPochhammerInf q ((t.1 : ℂ) * (torusPoint θ j / torusPoint θ k)) ≠ 0 := by
    apply qPochhammerInf_ne_zero
    rw [norm_mul, norm_div, OpenMathHelpers.norm_torusPoint_helper,
      OpenMathHelpers.norm_torusPoint_helper, div_self one_ne_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2
  -- The finite product is continuous, hence integrable on the compact box.
  have hw : Continuous (macdonaldTorusWeight N q t) := by
    unfold macdonaldTorusWeight
    apply continuous_finsetProd
    intro j hj
    apply continuous_finsetProd
    intro k hk
    exact ((continuous_qPochhammerInf q).comp (hratio j k)).div
      ((continuous_qPochhammerInf q).comp (continuous_const.mul (hratio j k))) (hden j k)
  have hpoint : Continuous (fun θ : Fin (N + 1) → ℝ => torusPoint θ) :=
    continuous_pi hz
  have hc : Continuous (torusPairIntegrand N q t f g) := by
    unfold torusPairIntegrand
    exact ((hf.comp hpoint).mul (((hg.comp hpoint).star).mul hw)).div_const _
  apply hc.continuousOn.integrableOn_compact
  rw [qPlancherelTorus]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

end PathLaws.Macdonald
