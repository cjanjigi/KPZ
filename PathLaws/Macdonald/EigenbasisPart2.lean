module

public import PathLaws.Macdonald.Defs.Polynomials
import PathLaws.Macdonald.EigenbasisAux
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial

/-! Finite-rank Macdonald eigenpolynomials from the shifts in Borodin–Corwin `difopSEC`.
The construction combines monicity in `MacSymFnSec` with the joint eigenrelation in `prop5`. -/

@[expose] public section
namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section
/-- Borodin–Corwin `prop5`: a strictly increasing natural sequence dominates its index. -/
lemma index_le_of_strictMono {r : ℕ} {f : Fin r → ℕ}
    (hf : StrictMono f) (i : Fin r) : i.val ≤ f i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < r := by omega
    have hstep := hf (show (⟨k, hk'⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt ((ih hk').trans_lt hstep)
/-- Borodin–Corwin `prop5`: the terminal indices in a finite ordered set. -/
def lastIndices (N r : ℕ) (hr : r ≤ N + 1) : Finset (Fin (N + 1)) :=
  Finset.univ.map ((Fin.castLEEmb hr).trans Fin.revPerm.toEmbedding)
/-- Borodin–Corwin `prop5`: the terminal indices uniquely minimize the staircase sum. -/
lemma staircase_minimum {N r : ℕ} {I : Finset (Fin (N + 1))}
    (hI : I.card = r) (hr : r ≤ N + 1) :
    r * (r - 1) / 2 ≤ ∑ i ∈ I, (N - i.val) ∧
      ((∑ i ∈ I, (N - i.val)) = r * (r - 1) / 2 ↔ I = lastIndices N r hr) := by
  classical
  -- Reverse the selected indices and list them in increasing order.
  let J := I.map Fin.revPerm.toEmbedding
  have hJ : J.card = r := by simpa [J] using hI
  let e := J.orderEmbOfFin hJ
  have he : Finset.univ.map e.toEmbedding = J := Finset.map_orderEmbOfFin_univ J hJ
  have hweights : (∑ i ∈ I, (N - i.val)) = ∑ j : Fin r, (e j).val := by
    calc
      _ = ∑ j ∈ J, j.val := by
        change _ = ∑ j ∈ I.map Fin.revPerm.toEmbedding, j.val
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ => by simp [Fin.revPerm, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
      _ = _ := by rw [← he, Finset.sum_map]; rfl
  have htriangle : (∑ j : Fin r, j.val) = r * (r - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
  have hlower (j : Fin r) : j.val ≤ (e j).val :=
    index_le_of_strictMono (fun _ _ h => e.strictMono h) j
  -- Each entry is at least its index, with equality throughout only in the initial segment.
  refine ⟨by rw [← htriangle, hweights]; exact Finset.sum_le_sum fun j _ => hlower j, ?_⟩
  constructor
  · intro h
    rw [hweights, ← htriangle] at h
    have hfun (j : Fin r) : (e j).val = j.val :=
      ((Finset.sum_eq_sum_iff_of_le (fun j _ => hlower j)).mp h.symm j (Finset.mem_univ j)).symm
    have hinit : J = Finset.univ.map (Fin.castLEEmb hr) := by
      rw [← he]
      congr 1
      exact Function.Embedding.ext fun j => Fin.ext (hfun j)
    have hback := congrArg (Finset.map Fin.revPerm.toEmbedding) hinit
    have hrev : (Fin.revPerm.toEmbedding.trans Fin.revPerm.toEmbedding :
        Fin (N + 1) ↪ Fin (N + 1)) = Function.Embedding.refl _ :=
      Function.Embedding.ext Fin.rev_rev
    simpa only [J, lastIndices, Finset.map_map, hrev, Finset.map_refl] using hback
  · rintro rfl
    rw [lastIndices, Finset.sum_map, ← htriangle]
    exact Finset.sum_congr rfl fun j _ => by
      have hj := j.isLt
      simp [Fin.revPerm, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
      omega
/-- Borodin–Corwin `prop5`: the eigenvalue at zero temperature is a power of the partition tail. -/
lemma eigenvalue_zeroT (N : ℕ) (q : QParameter) (r : ℕ)
    (hr : r ≤ N + 1) (lam : QPartition N) :
    macdonaldDifferenceEigenvalue N q zeroT r lam =
      (q.1 : ℂ) ^ (∑ k ∈ Finset.range r, lam.1 ⟨N - k, by omega⟩) := by
  classical
  have hmem : lastIndices N r hr ∈
      (Finset.univ : Finset (Fin (N + 1))).powersetCard r := by
    simp [lastIndices, Finset.mem_powersetCard]
  rw [macdonaldDifferenceEigenvalue, Finset.sum_eq_single_of_mem _ hmem]
  · have hcard := (Finset.mem_powersetCard.mp hmem).2
    rw [(staircase_minimum hcard hr).2.mpr rfl, Nat.sub_self, pow_zero, mul_one]
    congr 1
    rw [lastIndices, Finset.sum_map, ← Fin.sum_univ_eq_sum_range (fun k => lam.1 ⟨N - k, by omega⟩)]
    exact Finset.sum_congr rfl fun k _ => congrArg lam.1 (Fin.ext (by
      simp [Fin.revPerm, Fin.val_rev, Nat.succ_sub_succ_eq_sub]))
  · intro I hI hne
    have hmin := staircase_minimum (Finset.mem_powersetCard.mp hI).2 hr
    have hpos : 0 < (∑ i ∈ I, (N - i.val)) - r * (r - 1) / 2 :=
      Nat.sub_pos_of_lt (lt_of_le_of_ne hmin.1 (Ne.symm (hne ∘ hmin.2.mp)))
    simp [zeroT, zero_pow hpos.ne']
/-- Borodin–Corwin `prop5`: the spectral coordinate of a partition. -/
def spectralCoordinate {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition N) (i : Fin (N + 1)) : ℝ :=
  q.1 ^ lam.1 i * t.1 ^ (N - i.val)
/-- Borodin–Corwin `prop5`: positive temperature makes the spectral coordinates strictly increasing. -/
lemma spectralCoordinate_strictMono {N : ℕ} (q : QParameter) (t : TParameter)
    (ht : 0 < t.1) (lam : QPartition N) : StrictMono (spectralCoordinate q t lam) := by
  intro i j hij
  have hq := (pow_right_strictAnti₀ q.2.1 q.2.2).antitone (lam.2 hij.le)
  have ht' := (pow_right_strictAnti₀ ht t.2.2) (show N - j.val < N - i.val by
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega)
  exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hq ht' (pow_pos q.2.1 _) (pow_nonneg ht.le _)
/-- Borodin–Corwin `prop5`: the scaled eigenvalue is an elementary symmetric polynomial. -/
lemma scaled_eigenvalue {N : ℕ} (q : QParameter) (t : TParameter)
    (r : ℕ) (hr : r ≤ N + 1) (lam : QPartition N) :
    (t.1 : ℂ) ^ (r * (r - 1) / 2) * macdonaldDifferenceEigenvalue N q t r lam =
      (Finset.univ.val.map (fun i => (spectralCoordinate q t lam i : ℂ))).esymm r := by
  rw [macdonaldDifferenceEigenvalue, Finset.esymm_map_val, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hmin := (staircase_minimum (Finset.mem_powersetCard.mp hI).2 hr).1
  simp only [spectralCoordinate, Complex.ofReal_mul, Complex.ofReal_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hmin]

end

end PathLaws.Macdonald
