module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
public import PathLaws.Macdonald.EigenbasisAux
import PathLaws.Macdonald.Givental
import PathLaws.Macdonald.Plancherel
import PathLaws.Polymer.OCY.QWhittakerPlancherelProbability
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

section
open MeasureTheory Set MvPolynomial PathLaws.Macdonald
open PathLaws.Macdonald.EigenbasisAux PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators Topology

noncomputable section

/-- Degree summation for Borodin–Corwin `tag8` at `t = 0`. The iterates
of the Plancherel exponential extend continuously to coincident alphabets. -/
theorem qWhittaker_plancherel_difference_exp (N : ℕ) (q : QParameter) (γ : PositiveTime) :
    ∃ F : ℕ → (Fin (N + 1) → ℂ) → ℂ,
      (∀ k, Continuous (F k)) ∧
      (∀ z, F 0 z = Complex.exp ((γ.1 : ℂ) * ∑ j, z j)) ∧
      (∀ k z, Function.Injective z → F (k + 1) z =
        differenceAction (q.1 : ℂ) 0 1 (F k) z) ∧
      ∀ k, let f := fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))
        Integrable f (qWhittakerLaw N q γ) ∧
        (F k (fun _ => 1) * (Real.exp (-γ.1 * (N + 1)) : ℂ)).re =
          ∫ lam, f lam ∂(qWhittakerLaw N q γ) := by
  classical
  choose P hzero hstep heval using fun d => qWhittaker_plancherel_difference_degree N d q (γ.1 : ℂ)
  let F := fun k (z : Fin (N + 1) → ℂ) => ∑' d, eval z (P d k)
  have hbound (d k : ℕ) (z : Fin (N + 1) → ℂ) (R : ℝ) (hR : ‖z‖ ≤ R) :
      ‖eval z (P d k)‖ ≤ (γ.1 * (∑ _ : Fin (N + 1), R)) ^ d / (d.factorial : ℝ) := by
    rw [heval]
    exact norm_plancherel_degree_le N d k q γ z R fun i => (norm_le_pi_norm z i).trans hR
  have hsum (k : ℕ) (z : Fin (N + 1) → ℂ) : Summable (fun d => eval z (P d k)) :=
    (NormedSpace.expSeries_div_hasSum_exp (γ.1 * (∑ _ : Fin (N + 1), ‖z‖))).summable.of_norm_bounded
      (hbound · k z ‖z‖ le_rfl)
  refine ⟨F, fun k => ?_, fun z => ?_, fun k z hz => ?_, fun k => ?_⟩
  · -- A common exponential majorant works on every bounded ball.
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hR := Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)
    apply (continuousOn_tsum (fun d => (continuous_eval (P d k)).continuousOn)
      (NormedSpace.expSeries_div_hasSum_exp (γ.1 * (∑ _ : Fin (N + 1), (‖z‖ + 1)))).summable
      (fun d w hw => hbound d k w _ ?_)).continuousAt hR
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact (norm_le_norm_sub_add w z).trans (by linarith)
  · -- The unshifted degree series sums to the Plancherel exponential.
    simp only [F, hzero]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  · -- Commute the finite sum of shifts with the convergent degree series.
    have hshift (d : ℕ) : eval z (P d (k + 1)) =
        differenceAction (q.1 : ℂ) 0 1 (fun w => eval w (P d k)) z := by
      simpa only [aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, zeroT, Complex.ofReal_zero]
        using eval_quotient q zeroT 1 (hstep d k) z hz
    simp only [F, hshift, differenceAction]
    rw [Summable.tsum_finsetSum]
    · simp only [tsum_mul_left]
    · exact fun I _ => (hsum k (scale (q.1 : ℂ) I z)).mul_left _
  · -- The degree fibres carry the actual Plancherel law at the all-ones alphabet.
    obtain ⟨hint, hmoment⟩ := qWhittaker_last_moment_hasSum_degree N q γ k
    refine ⟨hint, ?_⟩
    have hdegree (d : ℕ) :
        (eval (fun _ => 1) (P d k) * (Real.exp (-γ.1 * (N + 1)) : ℂ)).re =
          ∑ lam ∈ partitionsOfSize N d, qWhittakerMass N q γ lam * q.1 ^ (k * lam.1 (Fin.last N)) := by
      rw [heval, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro lam _
      rw [qWhittakerMass_eq_coefficient, ← Complex.ofReal_pow,
        mul_right_comm (qWhittakerP N q lam (fun _ => 1) *
          qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam), Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h := Complex.hasSum_re ((hsum k (fun _ => 1)).hasSum.mul_right
      (Real.exp (-γ.1 * (N + 1)) : ℂ))
    exact (h.congr_fun (fun d => (hdegree d).symm)).unique hmoment

open Complex Metric in
/-- The one-variable residue step in Borodin–Corwin `tag9` at `t = 0`,
with the circle enclosing the alphabet and excluding zero. -/
theorem qWhittaker_first_difference_circle (N : ℕ)
    (x : Fin (N + 1) → ℂ) (hx : Function.Injective x) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hinside : ∀ i, x i ∈ ball c R) (h0 : (0 : ℂ) ∉ closedBall c R)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall c R)) :
    let f := fun z => g z / z * ∏ j, x j / (x j - z)
    CircleIntegrable f c R ∧
      (∮ z in C(c, R), f z) = -(2 * (Real.pi : ℂ) * I) *
        ∑ i, subsetWeight (0 : ℂ) {i} x * g (x i) := by
  classical
  intro f
  let A := fun i => ∏ j ∈ Finset.univ.erase i, x j / (x j - x i)
  let G := fun z => g z / z
  let fᵢ := fun i z => -(x i * A i) * ((z - x i)⁻¹ • G z)
  have hG : DifferentiableOn ℂ G (closedBall c R) :=
    hg.div differentiableOn_id fun z hz hz0 => h0 (hz0 ▸ hz)
  have hw (i : Fin (N + 1)) : subsetWeight (0 : ℂ) {i} x = A i := by
    rw [subsetWeight, Finset.prod_eq_single i]
    · simp only [Finset.mem_singleton, not_true_eq_false, ite_false,
        true_and, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_one]
      apply Finset.prod_congr rfl
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      simp only [hji, ite_true, not_false_eq_true, pairWeight, zero_mul, zero_sub, neg_div]
      rw [← div_neg, neg_sub]
    · intro j _ hj
      simp only [Finset.mem_singleton, hj, false_and, ite_false, Finset.prod_const_one]
    · simp
  have hpieces (i : Fin (N + 1)) : CircleIntegrable (fᵢ i) c R :=
    (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz he => sphere_disjoint_ball.ne_of_mem hz (hinside i) (sub_eq_zero.mp he))).mul
      (hG.continuousOn.mono sphere_subset_closedBall))).circleIntegrable hR.le
  have hsplit : EqOn f (fun z => ∑ i, fᵢ i z) (sphere c R) := by
    intro z hz
    have hne (i : Fin (N + 1)) : z ≠ x i := fun he =>
      sphere_disjoint_ball.ne_of_mem hz (hinside i) he
    -- Interpolate the constant 1 and cancel every pole except the chosen node.
    have hone := congrArg (Polynomial.eval z)
      (Lagrange.sum_basis (s := Finset.univ) (v := x) hx.injOn Finset.univ_nonempty)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, Lagrange.basis, Polynomial.eval_prod,
      Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X] at hone
    calc
      f z = f z * 1 := (mul_one _).symm
      _ = ∑ i, fᵢ i z := by
        rw [← hone, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hcancel (j) (hj : j ∈ Finset.univ.erase i) :
            x j / (x j - z) * ((x i - x j)⁻¹ * (z - x j)) = x j / (x j - x i) := by
          have hxi := hx.ne (Finset.ne_of_mem_erase hj)
          rw [← neg_sub z (x j), ← neg_sub (x i) (x j)]
          field_simp [sub_ne_zero.mpr (hne j), sub_ne_zero.mpr hxi.symm]
        dsimp only [f, fᵢ, A, G, smul_eq_mul]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        calc
          _ = g z / z * (x i / (x i - z) * ((∏ j ∈ Finset.univ.erase i, x j / (x j - z)) *
              ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ * (z - x j))) := by ring
          _ = _ := by
            rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hcancel, ← neg_sub z (x i), div_neg]
            ring
  have hs : EqOn f (∑ i, fᵢ i) (sphere c |R|) := by
    rw [abs_of_pos hR]
    intro z hz
    simpa only [Finset.sum_apply] using hsplit hz
  refine ⟨(circleIntegrable_congr hs).mpr (CircleIntegrable.sum Finset.univ fun i _ => hpieces i), ?_⟩
  rw [circleIntegral.integral_congr hR.le hsplit, circleIntegral.integral_fun_sum (fun i _ => hpieces i),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcont : DiffContOnCl ℂ G (ball c R) :=
    (hG.mono closure_ball_subset_closedBall).diffContOnCl
  change (∮ z in C(c, R), -(x i * A i) * ((z - x i)⁻¹ • G z)) =
    -(2 * (Real.pi : ℂ) * I) * (subsetWeight (0 : ℂ) {i} x * g (x i))
  rw [hw i, circleIntegral.integral_const_mul,
    hcont.circleIntegral_sub_inv_smul (hinside i), smul_eq_mul]
  dsimp only [G]
  have hxi0 : x i ≠ 0 := fun he => h0 (he ▸ ball_subset_closedBall (hinside i))
  field_simp [hxi0]

open Complex Metric in
/-- One iteration of Borodin–Corwin `prop8` at zero Macdonald parameter.
The existing contour variables contribute the factors
`q (z_A - w) / (z_A - q w)` when the shift is represented by a new circle. -/
theorem qWhittaker_nested_circle_step (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (x : Fin (N + 1) → ℂ) (hx : Function.Injective x) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hinside : ∀ i, x i ∈ ball c R) (h0 : (0 : ℂ) ∉ closedBall c R)
    (z : Fin k → ℂ) (hz : ∀ a i, x i ≠ z a)
    (hpole : ∀ a w, w ∈ closedBall c R → (q.1 : ℂ) * w ≠ z a) :
    let Q : ℂ := q.1
    let g := fun w => Complex.exp ((γ.1 : ℂ) * (Q - 1) * w) *
      ∏ a, Q * (z a - w) / (z a - Q * w)
    let f := fun w => g w / w * ∏ j, x j / (x j - w)
    CircleIntegrable f c R ∧
      (∏ a, ∏ j, x j / (x j - z a)) * (∮ w in C(c, R), f w) =
        -(2 * (Real.pi : ℂ) * I) *
          differenceAction Q 0 1 (fun y => Complex.exp ((γ.1 : ℂ) * ∑ i, y i) *
            ∏ a, ∏ j, y j / (y j - z a)) x /
          Complex.exp ((γ.1 : ℂ) * ∑ i, x i) := by
  classical
  intro Q g f
  have hg : DifferentiableOn ℂ g (closedBall c R) := by
    apply (show DifferentiableOn ℂ (fun w => Complex.exp ((γ.1 : ℂ) * (Q - 1) * w)) _ by fun_prop).mul
    simpa only [Finset.prod_fn, Pi.div_apply] using DifferentiableOn.finsetProd (u := Finset.univ) (fun a _ =>
      (show DifferentiableOn ℂ (fun w => Q * (z a - w)) _ by fun_prop).div
        (by fun_prop) (fun w hw => sub_ne_zero.mpr (hpole a w hw).symm))
  obtain ⟨hint, hres⟩ := qWhittaker_first_difference_circle N x hx c R hR hinside h0 g hg
  refine ⟨hint, ?_⟩
  -- Separate the shifted coordinate in each existing spectral factor.
  have hratio (i : Fin (N + 1)) (a : Fin k) :
      (∏ j, scale Q {i} x j / (scale Q {i} x j - z a)) =
        (∏ j, x j / (x j - z a)) * (Q * (z a - x i) / (z a - Q * x i)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, scale Q {i} x j / (scale Q {i} x j - z a)) =
        ∏ j ∈ Finset.univ.erase i, x j / (x j - z a) :=
      Finset.prod_congr rfl fun j hj => by simp [scale, Finset.ne_of_mem_erase hj]
    rw [he, show scale Q {i} x i = Q * x i by simp only [scale, Finset.mem_singleton, ite_true]]
    have ha := sub_ne_zero.mpr (hz a i)
    have hb := sub_ne_zero.mpr (hpole a (x i) (ball_subset_closedBall (hinside i)))
    rw [← neg_sub (x i) (z a), ← neg_sub (Q * x i) (z a)]
    field_simp [ha, hb]
  have hexp (i : Fin (N + 1)) :
      Complex.exp ((γ.1 : ℂ) * ∑ j, scale Q {i} x j) /
          Complex.exp ((γ.1 : ℂ) * ∑ j, x j) =
        Complex.exp ((γ.1 : ℂ) * (Q - 1) * x i) := by
    rw [← Complex.exp_sub]
    apply congrArg Complex.exp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : (∑ j ∈ Finset.univ.erase i, scale Q {i} x j) = ∑ j ∈ Finset.univ.erase i, x j :=
      Finset.sum_congr rfl fun j hj => by simp [scale, Finset.ne_of_mem_erase hj]
    rw [he, show scale Q {i} x i = Q * x i by simp only [scale, Finset.mem_singleton, ite_true]]
    ring
  -- Insert the residue identity, then factor the shift of the exponential.
  rw [hres, differenceAction, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [← mul_assoc, mul_comm (∏ a, ∏ j, x j / (x j - z a)), mul_assoc, mul_div_assoc]
  apply congrArg ((-(2 * (Real.pi : ℂ) * I)) * ·)
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hratio, Finset.prod_mul_distrib, g]
  rw [← hexp i]
  ring

end
end

section
open MeasureTheory Set MvPolynomial PathLaws.Macdonald
open PathLaws.Macdonald.EigenbasisAux PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators Topology

noncomputable section
open Complex Metric

private abbrev CircleAngle := Icc (0 : ℝ) (2 * Real.pi)
private local instance : MeasureSpace CircleAngle := Measure.Subtype.measureSpace

private local instance : IsFiniteMeasure (volume : Measure CircleAngle) where
  measure_univ_lt_top := by
    rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

private def angleMeasure (k : ℕ) : Measure (Fin k → CircleAngle) :=
  Measure.pi fun _ => volume
private local instance (k : ℕ) : IsFiniteMeasure (angleMeasure k) :=
  inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : Fin k => (volume : Measure CircleAngle)))

-- Transfer the tangent-weighted circle integral to the compact angle subtype.
private theorem integral_circleAngle (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (hf : CircleIntegrable f c R) :
    Integrable (fun t : CircleAngle => (circleMap 0 R t.1 * I) * f (circleMap c R t.1)) ∧
    (∫ t : CircleAngle, (circleMap 0 R t.1 * I) * f (circleMap c R t.1)) =
      ∮ z in C(c, R), f z := by
  have hi := (circleIntegrable_iff R).mp hf
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity),
    integrableOn_iff_comap_subtypeVal measurableSet_Icc] at hi
  simp only [deriv_circleMap, smul_eq_mul, Function.comp_def] at hi
  refine ⟨hi, ?_⟩
  rw [integral_subtype (s := Icc (0 : ℝ) (2 * Real.pi)) measurableSet_Icc
    (fun t => (circleMap 0 R t * I) * f (circleMap c R t)), circleIntegral_def_Icc]
  simp only [deriv_circleMap, smul_eq_mul]

private theorem integral_angleMeasure_snoc {k : ℕ} {f : (Fin (k + 1) → CircleAngle) → ℂ}
    (hf : Integrable f (angleMeasure (k + 1))) :
    (∀ᵐ t ∂angleMeasure k, Integrable (fun u : CircleAngle => f (Fin.snoc t u))) ∧
    Integrable (fun t => ∫ u : CircleAngle, f (Fin.snoc t u)) (angleMeasure k) ∧
    (∫ t, f t ∂angleMeasure (k + 1)) =
      ∫ t, (∫ u : CircleAngle, f (Fin.snoc t u)) ∂angleMeasure k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => CircleAngle) (Fin.last k)
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure CircleAngle))
    (Fin.last k)
  change MeasurePreserving e (angleMeasure (k + 1)) (volume.prod (angleMeasure k)) at hp
  have hi : Integrable (f ∘ e.symm) (volume.prod (angleMeasure k)) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  -- Fubini separates the last angle with its original subtype measure.
  have he : f ∘ e.symm = fun p => f (Fin.snoc p.2 p.1) := by
    funext p
    rcases p with ⟨u, t⟩
    apply congrArg f
    apply e.injective
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [he] at hi
  refine ⟨hi.prod_left_ae, hi.integral_prod_right, ?_⟩
  rw [← hp.symm.integral_comp']
  change (∫ p, (f ∘ e.symm) p ∂_) = _
  rw [he, integral_prod_symm _ hi]

private def circleAlphabet {N k : ℕ} (c : Fin k → ℂ) (R : Fin k → ℝ) :
    Set (Fin (N + 1) → ℂ) :=
  {x | ∀ a i, x i ∈ ball (c a) (R a)}

private theorem isOpen_circleAlphabet {N k : ℕ} (c : Fin k → ℂ) (R : Fin k → ℝ) :
    IsOpen (circleAlphabet (N := N) c R) := by
  rw [show circleAlphabet (N := N) c R = (⋂ a : Fin k, ⋂ i : Fin (N + 1), (fun x : Fin (N + 1) → ℂ => x i) ⁻¹' ball (c a) (R a)) by
    ext x
    simp [circleAlphabet]]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i =>
    isOpen_ball.preimage (continuous_apply i)

private theorem dense_injective_alphabet (N : ℕ) :
    Dense {x : Fin (N + 1) → ℂ | Function.Injective x} := by
  have hpair (i j : Fin (N + 1)) (hij : i ≠ j) : Dense {x : Fin (N + 1) → ℂ | x i ≠ x j} := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨u, hne, hu⟩ := (dense_compl_singleton (x j)).exists_dist_lt (x i) hε
    refine ⟨Function.update x i u, ?_, ?_⟩

    · rw [mem_ball, dist_pi_lt_iff hε]
      intro l
      by_cases hl : l = i
      · simpa [hl, dist_comm] using hu
      · simpa [Function.update_of_ne hl] using hε
    · change Function.update x i u i ≠ Function.update x i u j
      simpa [Function.update_of_ne hij.symm] using hne
  let s : Fin (N + 1) → Fin (N + 1) → Set (Fin (N + 1) → ℂ) :=
    fun i j => if i = j then univ else {x | x i ≠ x j}
  have hd (i) (j) : Dense (s i j) := by
    by_cases hij : i = j
    · simp [s, hij, dense_univ]
    · simpa [s, hij] using hpair i j hij
  have ho (i) (j) : IsOpen (s i j) := by
    by_cases hij : i = j
    · simp [s, hij]
    · simpa [s, hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have he : {x : Fin (N + 1) → ℂ | Function.Injective x} = ⋂ i, ⋂ j, s i j := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, s]
    constructor
    · intro hx i j
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using hx.ne hij
    · intro hx i j h
      by_contra hij
      exact (by simpa [hij] using hx i j : x i ≠ x j) h
  rw [he]
  exact dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite (ho i))
    (fun i => dense_iInter_of_isOpen (ho i) (hd i))

private def nestedPair (Q u v : ℂ) : ℂ := Q * (u - v) / (u - Q * v)

private def nestedRow {N : ℕ} (q : QParameter) (γ : PositiveTime)
    (x : Fin (N + 1) → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z) / z *
    ∏ i, x i / (x i - z)

private def nestedAngleIntegrand {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (R : Fin k → ℝ) (x : Fin (N + 1) → ℂ) (t : Fin k → CircleAngle) : ℂ :=
  let z := fun b => circleMap (c b) (R b) (t b).1
  ∏ b, ((circleMap 0 (R b) (t b).1 * I) / -(2 * (Real.pi : ℂ) * I)) *
    nestedRow q γ x (z b) * ∏ a, if a < b then nestedPair (q.1 : ℂ) (z a) (z b) else 1

private theorem nestedAngleIntegrand_snoc {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin (k + 1) → ℂ) (R : Fin (k + 1) → ℝ) (x : Fin (N + 1) → ℂ)
    (t : Fin k → CircleAngle) (u : CircleAngle) :
    let z := fun a : Fin k => circleMap (c a.castSucc) (R a.castSucc) (t a).1
    let b := Fin.last k
    let w := circleMap (c b) (R b) u.1
    nestedAngleIntegrand q γ c R x (Fin.snoc t u) =
      nestedAngleIntegrand q γ (c ∘ Fin.castSucc) (R ∘ Fin.castSucc) x t *
        (((circleMap 0 (R b) u.1 * I) / -(2 * (Real.pi : ℂ) * I)) *
          nestedRow q γ x w * ∏ a, nestedPair (q.1 : ℂ) (z a) w) := by
  intro z b w
  unfold nestedAngleIntegrand
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, not_lt.mpr (Fin.le_last _), ite_false, mul_one, Fin.snoc_last, Fin.snoc_castSucc]
  · rw [Fin.prod_univ_castSucc]
    simp [b, w, z, Fin.castSucc_lt_last]

private def qNested {k : ℕ} (q : QParameter) (c : Fin k → ℂ) (R : Fin k → ℝ) : Prop :=
  ∀ a b, a < b → ∀ w ∈ closedBall (c b) (R b), (q.1 : ℂ) * w ∈ ball (c a) (R a)

private theorem continuousOn_nestedAngleIntegrand {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (R : Fin k → ℝ) (hR : ∀ a, 0 < R a)
    (h0 : ∀ a, (0 : ℂ) ∉ closedBall (c a) (R a)) (hq : qNested q c R) :
    ContinuousOn (Function.uncurry (nestedAngleIntegrand q γ c R))
      (circleAlphabet (N := N) c R ×ˢ (univ : Set (Fin k → CircleAngle))) := by
  let s := circleAlphabet (N := N) c R ×ˢ (univ : Set (Fin k → CircleAngle))
  let z := fun (b : Fin k) (p : (Fin (N + 1) → ℂ) × (Fin k → CircleAngle)) =>
    circleMap (c b) (R b) (p.2 b).1
  have hc (b : Fin k) : Continuous (z b) :=
    (continuous_circleMap _ _).comp (continuous_subtype_val.comp ((continuous_apply b).comp continuous_snd))
  have hz (b : Fin k) (p) : z b p ∈ sphere (c b) (R b) :=
    circleMap_mem_sphere _ (hR b).le _
  unfold Function.uncurry nestedAngleIntegrand
  dsimp only
  change ContinuousOn _ s
  apply continuousOn_finsetProd _ fun b _ => ?_
  refine ((show ContinuousOn (fun p => (circleMap 0 (R b) (p.2 b).1 * I) /
      -(2 * (Real.pi : ℂ) * I)) s from
    (((continuous_circleMap _ _).comp (continuous_subtype_val.comp
      ((continuous_apply b).comp continuous_snd))).mul continuous_const).div_const _ |>.continuousOn).mul
    ?_).mul (continuousOn_finsetProd _ fun a _ => ?_)
  · change ContinuousOn (fun p => nestedRow q γ p.1 (z b p)) s
    unfold nestedRow
    refine ((continuous_exp.comp ((continuous_const.mul (hc b)))).continuousOn.div
      (hc b).continuousOn (fun p _ hp => h0 b (hp ▸ sphere_subset_closedBall (hz b p)))).mul ?_
    apply continuousOn_finsetProd _ fun i _ => ?_
    have hi := ((continuous_apply i).comp continuous_fst : Continuous
      (fun p : (Fin (N + 1) → ℂ) × (Fin k → CircleAngle) => p.1 i)).continuousOn (s := s)
    exact hi.div (hi.sub (hc b).continuousOn) fun p hp he =>
      sphere_disjoint_ball.ne_of_mem (hz b p) (hp.1 b i) (sub_eq_zero.mp he).symm
  · by_cases hab : a < b
    · simp only [hab, ite_true, nestedPair]
      exact (continuousOn_const.mul ((hc a).continuousOn.sub (hc b).continuousOn)).div
        ((hc a).continuousOn.sub (continuousOn_const.mul (hc b).continuousOn))
        fun p _ he => sphere_disjoint_ball.ne_of_mem (hz a p)
          (hq a b hab _ (sphere_subset_closedBall (hz b p))) (sub_eq_zero.mp he)
    · simp only [hab, ite_false]
      exact continuousOn_const

private theorem integrable_nestedAngleIntegrand {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (R : Fin k → ℝ) (hR : ∀ a, 0 < R a)
    (h0 : ∀ a, (0 : ℂ) ∉ closedBall (c a) (R a)) (hq : qNested q c R)
    (x : Fin (N + 1) → ℂ) (hx : x ∈ circleAlphabet c R) :
    Integrable (nestedAngleIntegrand q γ c R x) (angleMeasure k) := by
  have : CompactSpace CircleAngle := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  let e : (Fin k → CircleAngle) → (Fin (N + 1) → ℂ) × (Fin k → CircleAngle) := fun t => (x, t)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hm : MapsTo e univ (circleAlphabet c R ×ˢ univ) := fun _ _ => ⟨hx, mem_univ _⟩
  exact continuousOn_univ.mp ((continuousOn_nestedAngleIntegrand (N := N) q γ c R hR h0 hq).comp
    (s := univ) (f := e) he.continuousOn hm)

private def alphabetExp {N : ℕ} (γ : PositiveTime) (x : Fin (N + 1) → ℂ) : ℂ :=
  Complex.exp ((γ.1 : ℂ) * ∑ i, x i)

private theorem nestedAngleIntegrand_factor {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (R : Fin k → ℝ) (t : Fin k → CircleAngle) :
    ∃ B : ℂ, ∀ x : Fin (N + 1) → ℂ,
      nestedAngleIntegrand q γ c R x t =
        B * ∏ a, ∏ i, x i / (x i - circleMap (c a) (R a) (t a).1) := by
  let z := fun b => circleMap (c b) (R b) (t b).1
  let B := ∏ b, ((circleMap 0 (R b) (t b).1 * I) / -(2 * (Real.pi : ℂ) * I)) *
    (Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z b) / z b) *
    ∏ a, if a < b then nestedPair (q.1 : ℂ) (z a) (z b) else 1
  refine ⟨B, fun x => ?_⟩
  dsimp only [nestedAngleIntegrand, nestedRow, B, z]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ => by ring

private theorem nestedAngleIntegrand_integral_snoc {N k : ℕ} (q : QParameter) (γ : PositiveTime)
    (c : Fin (k + 1) → ℂ) (R : Fin (k + 1) → ℝ) (hR : ∀ a, 0 < R a)
    (h0 : ∀ a, (0 : ℂ) ∉ closedBall (c a) (R a)) (hq : qNested q c R)
    (x : Fin (N + 1) → ℂ) (hx : x ∈ circleAlphabet c R) (hinj : Function.Injective x)
    (t : Fin k → CircleAngle) :
    Integrable (fun u : CircleAngle => nestedAngleIntegrand q γ c R x (Fin.snoc t u)) ∧
    alphabetExp γ x * (∫ u : CircleAngle, nestedAngleIntegrand q γ c R x (Fin.snoc t u)) =
      differenceAction (q.1 : ℂ) 0 1 (fun y =>
        alphabetExp γ y * nestedAngleIntegrand q γ (c ∘ Fin.castSucc) (R ∘ Fin.castSucc) y t) x := by
  let z := fun a : Fin k => circleMap (c a.castSucc) (R a.castSucc) (t a).1
  let b := Fin.last k
  let C := -(2 * (Real.pi : ℂ) * I)
  have hC : C ≠ 0 := by
    dsimp [C]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  have hz (a : Fin k) : z a ∈ sphere (c a.castSucc) (R a.castSucc) :=
    circleMap_mem_sphere _ (hR a.castSucc).le _
  obtain ⟨hcircle, hstep⟩ := qWhittaker_nested_circle_step N k q γ x hinj (c b) (R b) (hR b)
    (hx b) (h0 b) z
    (fun a i => (sphere_disjoint_ball.ne_of_mem (hz a) (hx a.castSucc i)).symm)
    (fun a w hw => (sphere_disjoint_ball.ne_of_mem (hz a)
      (hq a.castSucc b (Fin.castSucc_lt_last a) w hw)).symm)
  obtain ⟨B, hB⟩ := nestedAngleIntegrand_factor q γ (c ∘ Fin.castSucc) (R ∘ Fin.castSucc) t
  let P := fun y : Fin (N + 1) → ℂ => ∏ a, ∏ i, y i / (y i - z a)
  have hP (y) : nestedAngleIntegrand q γ (c ∘ Fin.castSucc) (R ∘ Fin.castSucc) y t = B * P y := hB y
  let f := fun w => (Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * w) *
      ∏ a, nestedPair (q.1 : ℂ) (z a) w) / w * ∏ i, x i / (x i - w)
  have hrow (u : CircleAngle) :
      nestedAngleIntegrand q γ c R x (Fin.snoc t u) =
        (B * P x / C) * ((circleMap 0 (R b) u.1 * I) * f (circleMap (c b) (R b) u.1)) := by
    rw [nestedAngleIntegrand_snoc, hP]
    dsimp only [f, nestedRow]
    ring
  have hr : ∀ y, alphabetExp γ y * nestedAngleIntegrand q γ (c ∘ Fin.castSucc) (R ∘ Fin.castSucc) y t =
      B * (alphabetExp γ y * P y) := by
    intro y
    rw [hP]
    ring
  -- Pull the integrability and the value back through the same last-circle chart.
  obtain ⟨hi, he⟩ := integral_circleAngle f (c b) (R b) hcircle
  simp only [hrow, integral_const_mul, he, hr]
  refine ⟨hi.const_mul _, ?_⟩
  have hres : P x * (∮ w in C(c b, R b), f w) =
      C * differenceAction (q.1 : ℂ) 0 1 (fun y => alphabetExp γ y * P y) x / alphabetExp γ x := hstep
  have hact : differenceAction (q.1 : ℂ) 0 1 (fun y => B * (alphabetExp γ y * P y)) x =
      B * differenceAction (q.1 : ℂ) 0 1 (fun y => alphabetExp γ y * P y) x := by
    simp only [differenceAction, Finset.mul_sum, mul_left_comm B]
  rw [hact, show (B * P x / C) * (∮ w in C(c b, R b), f w) =
    (B / C) * (P x * (∮ w in C(c b, R b), f w)) by ring, hres]
  field_simp [hC, alphabetExp, Complex.exp_ne_zero]

/-- The arbitrary-order circle induction in Borodin–Corwin `prop8` and
`prop8tzero` for the Plancherel exponential, including coincident alphabets. -/
private theorem qWhittaker_plancherel_nested_circle {N : ℕ} (q : QParameter) (γ : PositiveTime)
    (F : ℕ → (Fin (N + 1) → ℂ) → ℂ)
    (hcont : ∀ k, Continuous (F k))
    (hbase : ∀ x, F 0 x = alphabetExp γ x)
    (hstep : ∀ k x, Function.Injective x →
      F (k + 1) x = differenceAction (q.1 : ℂ) 0 1 (F k) x)
    (k : ℕ) (c : Fin k → ℂ) (R : Fin k → ℝ) (hR : ∀ a, 0 < R a)
    (h0 : ∀ a, (0 : ℂ) ∉ closedBall (c a) (R a)) (hq : qNested q c R)
    (x : Fin (N + 1) → ℂ) (hx : x ∈ circleAlphabet c R) :
    Integrable (nestedAngleIntegrand q γ c R x) (angleMeasure k) ∧
      alphabetExp γ x * (∫ t, nestedAngleIntegrand q γ c R x t ∂angleMeasure k) = F k x := by
  -- Compact angle products make all the contour integrands integrable.
  refine ⟨integrable_nestedAngleIntegrand q γ c R hR h0 hq x hx, ?_⟩
  induction k generalizing x with
  | zero =>
    simp only [hbase, nestedAngleIntegrand, Fintype.prod_empty, integral_const, angleMeasure,
      Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul, mul_one]
  | succ k ih =>
    let c' := c ∘ Fin.castSucc
    let R' := R ∘ Fin.castSucc
    have hs : qNested q c' R' :=
      fun a b hab w hw => hq a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) w hw
    let M := fun x : Fin (N + 1) → ℂ => alphabetExp γ x *
      (∫ t, nestedAngleIntegrand q γ c R x t ∂angleMeasure (k + 1))
    have : CompactSpace CircleAngle := isCompact_iff_compactSpace.mp isCompact_Icc
    have hc : ContinuousOn M (circleAlphabet c R) := by
      apply (show Continuous (alphabetExp (N := N) γ) from by unfold alphabetExp; fun_prop).continuousOn.mul
      exact continuousOn_integral_of_compact_support isCompact_univ
        (continuousOn_nestedAngleIntegrand q γ c R hR h0 hq) (fun _ t _ h => (h (mem_univ t)).elim)
    -- Continuity extends the calculation on injective alphabets to the common domain.
    suffices he : EqOn M (F (k + 1)) (circleAlphabet c R ∩ {y | Function.Injective y}) by
      exact he.of_subset_closure hc (hcont _).continuousOn inter_subset_left
        ((dense_injective_alphabet N).open_subset_closure_inter (isOpen_circleAlphabet c R)) hx
    intro y hy
    obtain ⟨hy, hinj⟩ := hy
    -- Earlier circles enclose each shifted alphabet used by the first difference operator.
    have hshift (i : Fin (N + 1)) : scale (q.1 : ℂ) {i} y ∈ circleAlphabet c' R' := by
      intro a j
      by_cases hij : j = i
      · simpa [scale, c', R', hij] using
          hq a.castSucc (Fin.last k) (Fin.castSucc_lt_last a) (y i)
            (ball_subset_closedBall (hy (Fin.last k) i))
      · simpa [scale, c', R', hij] using hy a.castSucc j
    let g := fun (z : Fin (N + 1) → ℂ) t => alphabetExp γ z * nestedAngleIntegrand q γ c' R' z t
    have hg (i : Fin (N + 1)) :
        Integrable (g (scale (q.1 : ℂ) {i} y)) (angleMeasure k) :=
      (integrable_nestedAngleIntegrand q γ c' R' (fun a => hR a.castSucc)
        (fun a => h0 a.castSucc) hs _ (hshift i)).const_mul _
    -- Fubini exposes the last circle, then the residue step acts on the earlier integrand.
    change alphabetExp γ y * (∫ t, nestedAngleIntegrand q γ c R y t ∂angleMeasure (k + 1)) = _
    rw [(integral_angleMeasure_snoc (integrable_nestedAngleIntegrand q γ c R hR h0 hq y hy)).2.2,
      ← integral_const_mul, hstep k y hinj]
    calc
      _ = ∫ t, differenceAction (q.1 : ℂ) 0 1 (fun z => g z t) y ∂angleMeasure k := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t =>
          (nestedAngleIntegrand_integral_snoc q γ c R hR h0 hq y hy hinj t).2
      _ = differenceAction (q.1 : ℂ) 0 1 (F k) y := by
        -- Commute the finite sum of shifts and use the previous contour formula.
        simp only [differenceAction, Finset.powersetCard_one, Finset.sum_map,
          Function.Embedding.coeFn_mk]
        rw [integral_finsetSum _ fun i _ => (hg i).const_mul _]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul]
        apply congrArg (subsetWeight (0 : ℂ) {i} y * ·)
        dsimp only [g]
        rw [integral_const_mul]
        exact ih c' R' (fun a => hR a.castSucc) (fun a => h0 a.castSucc) hs _ (hshift i)

/-- The zero-drift last-part moment on nested circles, Borodin–Corwin
`prop8tzero` and BCF `mukdef`. Each angle integral uses its compact product
measure, with the normalized circle tangents included in the integrand. -/
private theorem qWhittaker_last_moment_nested_circle (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (c : Fin k → ℂ) (R : Fin k → ℝ) (hR : ∀ a, 0 < R a)
    (h0 : ∀ a, (0 : ℂ) ∉ closedBall (c a) (R a)) (hq : qNested q c R)
    (h1 : ∀ a, (1 : ℂ) ∈ ball (c a) (R a)) :
    Integrable (nestedAngleIntegrand (N := N) q γ c R (fun _ => 1)) (angleMeasure k) ∧
      Integrable (fun lam : QPartition N => q.1 ^ (k * lam.1 (Fin.last N))) (qWhittakerLaw N q γ) ∧
      (∫ t, nestedAngleIntegrand (N := N) q γ c R (fun _ => 1) t ∂angleMeasure k).re =
        ∫ lam : QPartition N, q.1 ^ (k * lam.1 (Fin.last N)) ∂(qWhittakerLaw N q γ) := by
  obtain ⟨F, hc, hb, hs, hm⟩ := qWhittaker_plancherel_difference_exp N q γ
  obtain ⟨hint, heq⟩ := qWhittaker_plancherel_nested_circle q γ F hc hb hs k c R hR h0 hq
    (fun _ => 1) (fun a _ => h1 a)
  obtain ⟨hmint, hmeq⟩ := hm k
  refine ⟨hint, hmint, ?_⟩
  rw [← hmeq, ← heq, alphabetExp, Complex.ofReal_exp, mul_right_comm]
  rw [← Complex.exp_add, show (γ.1 : ℂ) * (∑ _ : Fin (N + 1), (1 : ℂ)) +
      ((-γ.1 * (N + 1) : ℝ) : ℂ) = 0 by simp [Complex.ofReal_mul, mul_comm],
    Complex.exp_zero, one_mul]

end
end
