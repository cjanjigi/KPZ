module

public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Ring.InfiniteProd

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- Partitions of length at most `N + 1` with zero padding, BCF `theorem26`. -/
abbrev QPartition (N : ℕ) := {lam : Fin (N + 1) → ℕ // Antitone lam}

/-- The parameter of a q-Whittaker law, BCF `theorem26`. -/
abbrev QParameter := Set.Ioo (0 : ℝ) 1

/-- The finite and infinite q-Pochhammer products, BCF `mukprop`, `deteqn`. -/
def qPochhammer (q : QParameter) (a : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - a * (q.1 : ℂ) ^ k)

/-- The infinite product in BCF `deteqn`. -/
def qPochhammerInf (q : QParameter) (a : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - a * (q.1 : ℂ) ^ k)

/-- The infinite product in BCF `deteqn` is continuous in its complex argument. -/
theorem continuous_qPochhammerInf (q : QParameter) : Continuous (qPochhammerInf q) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  simp only [ContinuousAt, qPochhammerInf, sub_eq_add_neg]
  -- On a neighborhood of the argument, one summable geometric sequence
  -- dominates the deviations of all product factors from one.
  refine tendsto_tprod_one_add_of_dominated_convergence
    ((summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left (‖a‖ + 1))
    (fun m => (continuous_id.mul continuous_const).neg.continuousAt)
    (((continuous_norm.tendsto a).eventually_lt_const (lt_add_one _)).mono fun b hb m => ?_)
  change ‖-(b * (q.1 : ℂ) ^ m)‖ ≤ (‖a‖ + 1) * q.1 ^ m
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
  exact mul_le_mul_of_nonneg_right hb.le (pow_nonneg q.2.1.le _)

/-- The finite q-Whittaker Givental sum, Borodin–Corwin `135`. Every free
entry is bounded by the largest part and the sum is over interlacing arrays. -/
def qWhittakerP (N : ℕ) (q : QParameter) (lam : QPartition N)
    (z : Fin (N + 1) → ℂ) : ℂ := by
  classical
  let Array := (Σ k : Fin N, Fin (k.val + 1)) → Fin (lam.1 0 + 1)
  let entry (a : Array) (k : Fin (N + 1)) (i : Fin (k.val + 1)) : ℕ :=
    if h : k.val < N then (a ⟨⟨k.val, h⟩, i⟩).val else lam.1 ⟨i.val, by omega⟩
  let interlaces (a : Array) : Prop := ∀ (k : Fin N) (i : Fin (k.val + 1)),
    entry a k.succ i.castSucc ≥ entry a k.castSucc i ∧
      entry a k.castSucc i ≥ entry a k.succ i.succ
  let qfac := fun m => qPochhammer q q.1 m
  exact ∑ a ∈ (Finset.univ : Finset Array).filter interlaces,
    (∏ k : Fin (N + 1), z k ^
      ((∑ i : Fin (k.val + 1), entry a k i) -
        ∑ i : Fin k.val, entry a ⟨k.val - 1, by omega⟩ ⟨i.val, by change i.val < k.val - 1 + 1; omega⟩)) *
    ∏ k : Fin N, ∏ i : Fin (k.val + 1),
      qfac (entry a k.succ i.castSucc - entry a k.succ i.succ) /
        (qfac (entry a k.succ i.castSucc - entry a k.castSucc i) *
          qfac (entry a k.castSucc i - entry a k.succ i.succ))

/-- The torus scalar product integrand for the Plancherel specialization,
Borodin–Corwin `Qlemma`. Unit circles are pulled back by `zⱼ = exp(i θⱼ)`. -/
def qPlancherelIntegrand (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) (θ : Fin (N + 1) → ℝ) : ℂ :=
  let z := fun j => Complex.exp (Complex.I * (θ j : ℂ))
  Complex.exp ((γ.1 : ℂ) * ∑ j, z j) * star (qWhittakerP N q lam z) *
    (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, qPochhammerInf q (z j / z k)) /
    ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))

/-- The torus for the real parameter measure of Borodin–Corwin `Qlemma`. -/
def qPlancherelTorus (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  Set.pi Set.univ (fun _ => Icc (-Real.pi) Real.pi)

private theorem continuous_qPlancherelIntegrand (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) : Continuous (qPlancherelIntegrand N q γ lam) := by
  let z := fun (θ : Fin (N + 1) → ℝ) j => Complex.exp (Complex.I * (θ j : ℂ))
  have hz (j : Fin (N + 1)) : Continuous (fun θ => z θ j) := by
    dsimp only [z]
    fun_prop
  -- The circle coordinates are nonzero, so each ratio is continuous.
  have hprod (j k : Fin (N + 1)) :
      Continuous (fun θ => qPochhammerInf q (z θ j / z θ k)) := by
    exact (continuous_qPochhammerInf q).comp ((hz j).div (hz k) fun _ => Complex.exp_ne_zero _)
  -- The finite Givental sum is a polynomial in the circle coordinates.
  have hpoly : Continuous (fun θ => qWhittakerP N q lam (z θ)) := by
    unfold qWhittakerP
    dsimp only
    fun_prop
  change Continuous (fun θ =>
    Complex.exp ((γ.1 : ℂ) * ∑ j, z θ j) * star (qWhittakerP N q lam (z θ)) *
      (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
        qPochhammerInf q (z θ j / z θ k)) /
      ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ)))
  exact (((continuous_const.mul (continuous_finsetSum _ fun j _ => hz j)).cexp.mul
    hpoly.star).mul (continuous_finsetProd _ fun j _ =>
    continuous_finsetProd _ fun k _ => hprod j k)).div_const _

/-- The guard for the torus formula of Borodin–Corwin `Qlemma`. -/
theorem integrable_qPlancherel (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) :
    IntegrableOn (qPlancherelIntegrand N q γ lam) (qPlancherelTorus N) := by
  -- The torus parameter box is compact and has locally finite volume.
  exact (continuous_qPlancherelIntegrand N q γ lam).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The mass in BCF `tag1` at `t = 0` and `ãⱼ = 1`, evaluated by
Borodin–Corwin's torus formula `Qlemma` and the squared-norm factor there. -/
def qWhittakerMass (N : ℕ) (q : QParameter) (γ : PositiveTime) (lam : QPartition N) : ℝ :=
  have _h := integrable_qPlancherel N q γ lam
  (qWhittakerP N q lam (fun _ => 1) *
    (∏ j : Fin N, qPochhammerInf q
      ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1))) *
    (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) *
    (Real.exp (-γ.1 * (N + 1)) : ℂ)).re

/-- The Plancherel q-Whittaker law in BCF `theorem26`, specialized to zero drift. -/
def qWhittakerLaw (N : ℕ) (q : QParameter) (γ : PositiveTime) : Measure (QPartition N) :=
  Measure.count.withDensity (fun lam => ENNReal.ofReal (qWhittakerMass N q γ lam))

/-- The exact zero-drift parameters of BCF `scalings`. -/
def qWhittakerQ (ε : PositiveTime) : QParameter :=
  ⟨Real.exp (-ε.1), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ε.2)⟩

/-- The Plancherel time of BCF `scalings`. -/
def qWhittakerGamma (τ ε : PositiveTime) : PositiveTime :=
  ⟨τ.1 / ε.1 ^ 2, div_pos τ.2 (sq_pos_of_pos ε.2)⟩

/-- The centered top row of BCF `theorem26`, including its last coordinate. -/
def qWhittakerRescale (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) : TodaState N :=
  fun j => ε.1 * ((lam.1 j : ℝ) - τ.1 / ε.1 ^ 2) +
    ((N : ℝ) - 2 * j.val) * Real.log ε.1

/-- The negative q-Laplace parameter of BCF `scalings`. -/
def qWhittakerZeta (N : ℕ) (τ ε u : PositiveTime) : ℝ :=
  -(ε.1 ^ (N + 1) * Real.exp (τ.1 / ε.1) * u.1)

/-- The real q-Laplace test of BCF `thmlaplaceeqn` at negative parameter. -/
def qLaplaceTest (N : ℕ) (q : QParameter) (ζ : Set.Iio (0 : ℝ))
    (lam : QPartition N) : ℝ :=
  ((qPochhammerInf q ((ζ.1 : ℂ) * (q.1 : ℂ) ^ lam.1 (Fin.last N)))⁻¹).re

end
end KPZErgodicity.GridTail
end
