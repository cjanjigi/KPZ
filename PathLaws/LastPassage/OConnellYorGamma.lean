module

public import PathLaws.LastPassage.PitmanCanonicalWord
import Mathlib.Tactic

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- O'Connell–Yor §1, (4): the infimum convolution of two continuous paths. -/
noncomputable def oconnellYorInf (f g : NonnegativePath) : NonnegativePath :=
  ⟨fun t => g t + runningGapMinimum f g t,
    g.continuous.add (continuous_runningGapMinimum f g)⟩

/-- O'Connell–Yor §1, (5): the supremum convolution of two continuous paths. -/
noncomputable def oconnellYorSup (f g : NonnegativePath) : NonnegativePath :=
  ⟨fun t => g t - runningGapMinimum g f t,
    g.continuous.sub (continuous_runningGapMinimum g f)⟩

/-- O'Connell–Yor §1, (7): the left-associated infimum chain. -/
noncomputable def oconnellYorChain : (n : ℕ) → (Fin (n + 1) → NonnegativePath) →
    NonnegativePath
  | 0, f => f 0
  | n + 1, f => oconnellYorInf (oconnellYorChain n (fun i => f i.castSucc)) (f (Fin.last _))

/-- O'Connell–Yor §1, (8): the residual paths after the infimum chain. -/
noncomputable def oconnellYorResidual {n : ℕ} (f : Fin (n + 1) → NonnegativePath) :
    Fin n → NonnegativePath := fun i =>
  oconnellYorSup (f i.succ)
    (oconnellYorChain i.val (fun j => f ⟨j.val, by omega⟩))

/-- O'Connell–Yor §1, (6)–(8), extended by the identity at ranks zero and one. -/
noncomputable def oconnellYorGamma : (n : ℕ) → (Fin n → NonnegativePath) →
    Fin n → NonnegativePath
  | 0, f => f
  | n + 1, f => Fin.cons (oconnellYorChain n f)
      (oconnellYorGamma n (oconnellYorResidual f))

/-- O'Connell–Yor §1, (4), agrees with the second adjacent Pitman path for zero starts. -/
theorem oconnellYorInf_eq_adjacentPitmanSecond (f g : NonnegativePath) (hf : f 0 = 0) :
    oconnellYorInf f g = adjacentPitmanSecond f g := by
  -- Compare the minimum-gap formulas pointwise.
  ext t
  change g t + runningGapMinimum f g t = g t - f 0 + runningGapMinimum f g t
  rw [hf, sub_zero]

/-- O'Connell–Yor §1, (5), agrees with the first adjacent Pitman path for zero starts. -/
theorem oconnellYorSup_eq_adjacentPitmanFirst (f g : NonnegativePath) (hf : f 0 = 0) :
    oconnellYorSup f g = adjacentPitmanFirst g f := by
  -- Compare the minimum-gap formulas pointwise.
  ext t
  change g t - runningGapMinimum g f t = g t - f 0 - runningGapMinimum g f t
  rw [hf, sub_zero]

/-- O'Connell–Yor §1, (7): an infimum chain of zero-start paths starts at zero. -/
theorem oconnellYorChain_zero (n : ℕ) (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) : oconnellYorChain n f 0 = 0 := by
  -- Each infimum convolution of two zero-start paths starts at zero.
  induction n with
  | zero => exact hzero 0
  | succ n ih =>
    change oconnellYorInf (oconnellYorChain n (fun i => f i.castSucc)) (f (Fin.last _)) 0 = 0
    rw [oconnellYorInf_eq_adjacentPitmanSecond _ _ (ih _ (fun i => hzero i.castSucc))]
    exact (adjacentPitman_zero _ _).2

/-- O'Connell–Yor §1, (8): each residual path starts at zero. -/
theorem oconnellYorResidual_zero {n : ℕ} (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) (i : Fin n) : oconnellYorResidual f i 0 = 0 := by
  -- Each residual is the first adjacent path for the corresponding prefix.
  change oconnellYorSup (f i.succ)
    (oconnellYorChain i.val (fun j => f ⟨j.val, by omega⟩)) 0 = 0
  rw [oconnellYorSup_eq_adjacentPitmanFirst _ _ (hzero i.succ)]
  exact (adjacentPitman_zero _ _).1

/-- O'Connell–Yor §1, (4): the infimum convolution attains its minimum. -/
theorem oconnellYorInf_attained (f g : NonnegativePath) (t : ℝ≥0) :
    ∃ s ∈ Set.Icc 0 t, oconnellYorInf f g t = f s + g t - g s ∧
      ∀ u ∈ Set.Icc 0 t, oconnellYorInf f g t ≤ f u + g t - g u := by
  -- Transfer the attained gap minimum to the convolution.
  obtain ⟨s, hs, heq, hmin⟩ := runningGapMinimum_attained f g t
  refine ⟨s, hs, ?_, ?_⟩
  · change g t + runningGapMinimum f g t = _
    rw [heq]
    ring
  · intro u hu
    change g t + runningGapMinimum f g t ≤ _
    rw [heq]
    have h := hmin u hu
    linarith

/-- O'Connell–Yor §1, (5): the supremum convolution attains its maximum. -/
theorem oconnellYorSup_attained (f g : NonnegativePath) (t : ℝ≥0) :
    ∃ s ∈ Set.Icc 0 t, oconnellYorSup f g t = f s + g t - g s ∧
      ∀ u ∈ Set.Icc 0 t, f u + g t - g u ≤ oconnellYorSup f g t := by
  -- Negating the reversed gap minimum gives the maximum.
  obtain ⟨s, hs, heq, hmin⟩ := runningGapMinimum_attained g f t
  refine ⟨s, hs, ?_, ?_⟩
  · change g t - runningGapMinimum g f t = _
    rw [heq]
    ring
  · intro u hu
    change _ ≤ g t - runningGapMinimum g f t
    rw [heq]
    have h := hmin u hu
    linarith

/-- The extension of O'Connell–Yor §1, (7)–(8), is the identity at rank one. -/
theorem oconnellYorGamma_one (f : Fin 1 → NonnegativePath) :
    oconnellYorGamma 1 f = f := by
  -- The only coordinate is the length-one infimum chain.
  funext i
  fin_cases i
  rfl

/-- O'Connell–Yor §1, (6): the rank-two transform is the reversed Pitman pair. -/
theorem oconnellYorGamma_two (f : Fin 2 → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) (i : Fin 2) :
    oconnellYorGamma 2 f i = pitmanCanonicalAction f i.rev := by
  -- Expand the recursion and select each of the two adjacent coordinates.
  fin_cases i <;>
    simp [oconnellYorGamma, oconnellYorChain, oconnellYorResidual,
      pitmanCanonicalAction, pitmanCanonicalWord, pitmanSweep, pitmanWordAction,
      pitmanStep, adjacentPitmanUpdate, oconnellYorInf_eq_adjacentPitmanSecond _ _ (hzero _),
      oconnellYorSup_eq_adjacentPitmanFirst _ _ (hzero _)]

private theorem word_append {n : ℕ} (u v : List ℕ) (f : Fin n → NonnegativePath) :
    pitmanWordAction (u ++ v) f = pitmanWordAction v (pitmanWordAction u f) := by
  -- Folding a concatenation applies the first word first.
  simp only [pitmanWordAction, List.foldl_append]

private theorem step_commute {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) (f : Fin n → NonnegativePath) :
    pitmanStep i (pitmanStep j f) = pitmanStep j (pitmanStep i f) := by
  -- Disjoint natural-index steps are the accepted disjoint updates.
  simpa only [pitmanStep, dite_eq_left hi, dite_eq_left hj] using
    adjacentPitmanUpdate_commute ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj (Or.inl hij) f

private theorem word_commute {n m : ℕ} (w : List ℕ) (hm : m + 1 < n)
    (hw : ∀ i ∈ w, i + 1 < m) (f : Fin n → NonnegativePath) :
    pitmanWordAction w (pitmanStep m f) = pitmanStep m (pitmanWordAction w f) := by
  -- Move the step at m past each disjoint step of the word.
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    have hi : i + 1 < m := hw i (by simp)
    have htail : ∀ j ∈ w, j + 1 < m := by
      intro j hj
      exact hw j (by simp [hj])
    change pitmanWordAction w (pitmanStep i (pitmanStep m f)) = _
    rw [step_commute (by omega) hm hi, ih htail]
    rfl

private theorem canonical_increasing {n m : ℕ} (hm : m < n)
    (f : Fin n → NonnegativePath) :
    pitmanWordAction (pitmanCanonicalWord (m + 1)) f =
      pitmanWordAction (pitmanCanonicalWord m) (pitmanWordAction (List.range m) f) := by
  -- Move the newest step past the smaller canonical word, then apply induction.
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [pitmanCanonicalWord, word_append, ih (by omega)]
    change pitmanWordAction (pitmanSweep m)
      (pitmanStep m (pitmanWordAction (pitmanCanonicalWord m)
        (pitmanWordAction (List.range m) f))) = _
    rw [← word_commute (pitmanCanonicalWord m) (by omega)
      (fun i hi => mem_pitmanCanonicalWord_valid hi)]
    rw [← word_append, ← pitmanCanonicalWord]
    rw [List.range_succ, word_append]
    rfl

private theorem increasing_sweep_state {n k : ℕ} (hk : k < n)
    (f : Fin n → NonnegativePath) (hzero : ∀ i, f i 0 = 0) :
    let g := pitmanWordAction (List.range k) f
    g ⟨k, hk⟩ = oconnellYorChain k (fun j => f ⟨j.val, by omega⟩) ∧
    (∀ (j : Fin n) (hj : j.val < k),
      g j = oconnellYorSup (f ⟨j.val + 1, by omega⟩)
        (oconnellYorChain j.val (fun l => f ⟨l.val, by omega⟩))) ∧
    (∀ j : Fin n, k < j.val → g j = f j) := by
  -- Each sweep step leaves its residual behind and advances the infimum chain.
  induction k with
  | zero =>
    simp only [List.range_zero, pitmanWordAction, List.foldl_nil]
    refine ⟨rfl, ?_, ?_⟩
    · intro j hj
      omega
    · intro j hj
      trivial
  | succ k ih =>
    have hp := ih (by omega)
    dsimp only at hp ⊢
    rw [List.range_succ, word_append]
    let g := pitmanWordAction (List.range k) f
    have hc := hp.1
    have hr := hp.2.1
    have hf := hp.2.2
    change pitmanStep k g ⟨k + 1, hk⟩ = _ ∧ _
    have hvalid : k + 1 < n := hk
    have hcur : g ⟨k, by omega⟩ =
        oconnellYorChain k (fun j => f ⟨j.val, by omega⟩) := hc
    have hnext : g ⟨k + 1, hk⟩ = f ⟨k + 1, hk⟩ := hf _ (by simp)
    have hchainzero := oconnellYorChain_zero k (fun j => f ⟨j.val, by omega⟩)
      (fun j => hzero _)
    constructor
    · -- The second updated coordinate is the extended infimum chain.
      rw [pitmanStep, dite_eq_left hvalid, adjacentPitmanUpdate_second, hcur, hnext]
      rw [← oconnellYorInf_eq_adjacentPitmanSecond _ _ hchainzero]
      rfl
    constructor
    · intro j hj
      by_cases hjk : j.val = k
      · -- The first updated coordinate is the new residual.
        obtain ⟨v, hv⟩ := j
        change v = k at hjk
        subst v
        change pitmanStep k g ⟨k, hv⟩ = _
        rw [pitmanStep, dite_eq_left hvalid, adjacentPitmanUpdate_first, hcur, hnext]
        rw [← oconnellYorSup_eq_adjacentPitmanFirst _ _ (hzero _)]
      · -- Earlier residuals are untouched by this update.
        change pitmanStep k g j = _
        rw [pitmanStep, dite_eq_left hvalid, adjacentPitmanUpdate_other]
        · exact hr j (by omega)
        · intro h
          exact hjk (congrArg Fin.val h)
        · intro h
          have := congrArg Fin.val h
          change j.val = k + 1 at this
          omega
    · intro j hj
      -- Later coordinates have not yet entered the sweep.
      change pitmanStep k g j = _
      rw [pitmanStep, dite_eq_left hvalid, adjacentPitmanUpdate_other]
      · exact hf j (by omega)
      · intro h
        have := congrArg Fin.val h
        change j.val = k at this
        omega
      · intro h
        have := congrArg Fin.val h
        change j.val = k + 1 at this
        omega

private theorem step_restrict {n i : ℕ} (hi : i + 1 < n)
    (f : Fin (n + 1) → NonnegativePath) :
    (fun j : Fin n => pitmanStep i f j.castSucc) =
      pitmanStep i (fun j : Fin n => f j.castSucc) := by
  -- A step wholly inside the prefix uses the same two input paths.
  funext j
  simp only [pitmanStep, dite_eq_left hi, dite_eq_left (show i + 1 < n + 1 by omega),
    adjacentPitmanUpdate, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> congr 2

private theorem word_restrict {n : ℕ} (w : List ℕ)
    (hw : ∀ i ∈ w, i + 1 < n) (f : Fin (n + 1) → NonnegativePath) :
    (fun j : Fin n => pitmanWordAction w f j.castSucc) =
      pitmanWordAction w (fun j : Fin n => f j.castSucc) := by
  -- Restrict after each step, which stays inside the prefix.
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    have hw' : ∀ j ∈ w, j + 1 < n := by
      intro j hj
      exact hw j (by simp [hj])
    change (fun j : Fin n => pitmanWordAction w (pitmanStep i f) j.castSucc) = _
    rw [ih hw', step_restrict hi]
    rfl

private theorem word_last {n : ℕ} (w : List ℕ)
    (hw : ∀ i ∈ w, i + 1 < n) (f : Fin (n + 1) → NonnegativePath) :
    pitmanWordAction w f (Fin.last n) = f (Fin.last n) := by
  -- Every step lies strictly before the last coordinate.
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    have hw' : ∀ j ∈ w, j + 1 < n := by
      intro j hj
      exact hw j (by simp [hj])
    change pitmanWordAction w (pitmanStep i f) (Fin.last n) = _
    rw [ih hw']
    rw [pitmanStep, dite_eq_left (show i + 1 < n + 1 by omega)]
    apply adjacentPitmanUpdate_other
    · intro h
      have hval := congrArg Fin.val h
      change n = i at hval
      omega
    · intro h
      have hval := congrArg Fin.val h
      change n = i + 1 at hval
      omega

/-- O'Connell–Yor §1, (6)–(8), equals the reversed DOV canonical Pitman action. -/
theorem oconnellYorGamma_eq_pitmanCanonicalAction (n : ℕ)
    (f : Fin n → NonnegativePath) (hzero : ∀ i, f i 0 = 0) (i : Fin n) :
    oconnellYorGamma n f i = pitmanCanonicalAction f i.rev := by
  -- At rank n + 1, sweep from left to right and recurse on the residual paths.
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let g := pitmanWordAction (List.range n) f
    have hs := increasing_sweep_state (n := n + 1) (k := n) (by omega) f hzero
    have hlast : g (Fin.last n) = oconnellYorChain n f := by
      have hprefix : (fun j : Fin (n + 1) => f ⟨j.val, by omega⟩) = f := by
        funext j
        congr 1
      have hindex : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      simpa only [g, hprefix, hindex] using hs.1
    have hres : (fun j : Fin n => g j.castSucc) = oconnellYorResidual f := by
      funext j
      have h := hs.2.1 j.castSucc (by simp)
      have hnext : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext rfl
      simpa only [g, oconnellYorResidual, Fin.val_castSucc, hnext] using h
    have hw : ∀ j ∈ pitmanCanonicalWord n, j + 1 < n := by
      intro j hj
      exact mem_pitmanCanonicalWord_valid hj
    have hword := canonical_increasing (n := n + 1) (m := n) (by omega) f
    change pitmanCanonicalAction f = pitmanWordAction (pitmanCanonicalWord n) g at hword
    cases i using Fin.cases with
    | zero =>
      -- The first Gamma coordinate is the chain, fixed at the last sweep coordinate.
      change oconnellYorChain n f = pitmanCanonicalAction f (0 : Fin (n + 1)).rev
      rw [hword]
      simpa using hlast.symm.trans (word_last (pitmanCanonicalWord n) hw g).symm
    | succ i =>
      -- The remaining coordinates come from the smaller canonical action.
      change oconnellYorGamma n (oconnellYorResidual f) i =
        pitmanCanonicalAction f i.succ.rev
      rw [ih (oconnellYorResidual f) (oconnellYorResidual_zero f hzero) i, hword]
      have hrestrict := congrFun (word_restrict (pitmanCanonicalWord n) hw g) i.rev
      rw [hres] at hrestrict
      simpa only [pitmanCanonicalAction, Fin.rev_succ] using hrestrict.symm

end PathLaws.DL
