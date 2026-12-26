module

public import PathLaws.Provider.KS.HalfLineGrid.GPlusGridCompAux
public import PathLaws.Frozen.KS.HalfLineGrid.MemInteriorMeshIndices

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set

private theorem meshIndices_insert_cut (ε : Ioi (0 : ℝ)) (s t : ℝ) (k : ℤ)
    (hsk : s < k * (ε : ℝ)) (hkt : k * (ε : ℝ) < t) :
    let L := interiorMeshIndices ε s ⟨k * (ε : ℝ), hsk⟩
    let R := interiorMeshIndices ε (k * (ε : ℝ)) ⟨t, hkt⟩
    let M := interiorMeshIndices ε s ⟨t, hsk.trans hkt⟩
    M = insert k (L ∪ R) ∧ k ∉ L ∪ R ∧ Disjoint L R := by
  let c := (k : ℝ) * (ε : ℝ)
  let L := interiorMeshIndices ε s ⟨c, hsk⟩
  let R := interiorMeshIndices ε c ⟨t, hkt⟩
  let M := interiorMeshIndices ε s ⟨t, hsk.trans hkt⟩
  have hL (j) : j ∈ L ↔ s < (j : ℝ) * ε ∧ j < k := by
    rw [mem_interiorMeshIndices, mem_Ioo]
    exact and_congr_right fun _ => (mul_lt_mul_iff_of_pos_right ε.property).trans Int.cast_lt
  have hR (j) : j ∈ R ↔ k < j ∧ (j : ℝ) * ε < t := by
    rw [mem_interiorMeshIndices, mem_Ioo]
    exact and_congr_left fun _ => (mul_lt_mul_iff_of_pos_right ε.property).trans Int.cast_lt
  change M = insert k (L ∪ R) ∧ k ∉ L ∪ R ∧ Disjoint L R
  refine ⟨?_, ?_, Finset.disjoint_left.mpr fun j hjL hjR =>
    ((hL j).1 hjL).2.not_gt ((hR j).1 hjR).1⟩
  · ext j
    rw [mem_interiorMeshIndices, mem_Ioo, Finset.mem_insert, Finset.mem_union, hL, hR]
    rcases lt_trichotomy j k with hj | rfl | hj
    · have hjc : (j : ℝ) * ε < c := mul_lt_mul_of_pos_right (Int.cast_lt.mpr hj) ε.property
      simp [hj, hj.ne, hj.not_gt, hjc.trans hkt]
    · simp [hsk, hkt]
    · have hcj : c < (j : ℝ) * ε := mul_lt_mul_of_pos_right (Int.cast_lt.mpr hj) ε.property
      simp [hj, hj.ne', hj.not_gt, hsk.trans hcj]
  · simp [hL, hR]

private theorem meshOrder_append {L R M : Finset ℤ} {k : ℤ}
    (hL : ∀ j ∈ L, j < k) (hR : ∀ j ∈ R, k < j)
    (hM : M = insert k (L ∪ R)) (hcard : M.card = L.card + 1 + R.card) :
    (M.orderEmbOfFin hcard : Fin _ → ℤ) =
      Fin.append (Fin.snoc (L.orderEmbOfFin rfl) k) (R.orderEmbOfFin rfl) := by
  let l : Fin L.card → ℤ := L.orderEmbOfFin rfl
  let r : Fin R.card → ℤ := R.orderEmbOfFin rfl
  have hl i : l i ∈ L := L.orderEmbOfFin_mem rfl i
  have hr i : r i ∈ R := R.orderEmbOfFin_mem rfl i
  have hsnoc_le (i : Fin (L.card + 1)) : Fin.snoc (α := fun _ => ℤ) l k i ≤ k := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact (hL _ (hl j)).le
  have hmono_snoc : StrictMono (Fin.snoc (α := fun _ => ℤ) l k) := by
    intro i j hij
    revert hij
    refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j
    · have hi : i ≠ Fin.last L.card := ne_of_lt hij
      obtain ⟨p, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hL _ (hl p)
    · have hi : i ≠ Fin.last L.card := fun he => (not_lt_of_ge (Fin.le_last j.castSucc)) (he ▸ hij)
      obtain ⟨p, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa only [Fin.snoc_castSucc] using (L.orderEmbOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  symm
  apply Finset.orderEmbOfFin_unique hcard
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, hM]
      refine Fin.lastCases ?_ (fun p => ?_) j
      · simp
      · rw [Fin.snoc_castSucc]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hl p))
    · rw [Fin.append_right, hM]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hr j))
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j hij => ?_) (fun j hij => ?_) j
    · simpa only [Fin.append_left] using hmono_snoc (show i < j from hij)
    · simpa only [Fin.append_left, Fin.append_right] using (hsnoc_le i).trans_lt (hR _ (hr j))
    · exfalso
      change L.card + 1 + i.val < j.val at hij
      omega
    · simpa only [Fin.append_right] using (R.orderEmbOfFin rfl).strictMono ((Fin.natAdd_lt_natAdd_iff _).mp hij)

private theorem pinned_append_snoc_left {a b : ℕ} (s c t : ℝ)
    (l : Fin a → ℝ) (r : Fin b → ℝ) (i : Fin (a + 2)) :
    pinnedCoordinates s t (Fin.append (Fin.snoc l c) r) ⟨i, by omega⟩ =
      pinnedCoordinates s c l i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact pinnedCoordinates_zero _ _ _
  · refine Fin.lastCases ?_ (fun p => ?_) j
    · rw [Fin.succ_last, pinnedCoordinates_last]
      have hi : (⟨(Fin.last (a + 1)).val, by simp; omega⟩ : Fin (a + 1 + b + 2)) =
          (Fin.castAdd b (Fin.last a)).succ.castSucc := Fin.ext (by simp)
      rw [hi, pinnedCoordinates_interior, Fin.append_left, Fin.snoc_last]
    · have hi : (⟨p.castSucc.succ.val, by omega⟩ : Fin (a + 1 + b + 2)) =
          (Fin.castAdd b p.castSucc).succ.castSucc := Fin.ext rfl
      rw [hi, pinnedCoordinates_interior, Fin.append_left, Fin.snoc_castSucc,
        ← Fin.castSucc_succ, pinnedCoordinates_interior]

private theorem pinned_append_snoc_right {a b : ℕ} (s c t : ℝ)
    (l : Fin a → ℝ) (r : Fin b → ℝ) (i : Fin (b + 2)) :
    pinnedCoordinates s t (Fin.append (Fin.snoc l c) r) (Fin.natAdd (a + 1) i) =
      pinnedCoordinates c t r i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hi : Fin.natAdd (a + 1) (0 : Fin (b + 2)) =
        (Fin.castAdd b (Fin.last a)).succ.castSucc := Fin.ext (by simp)
    rw [hi, pinnedCoordinates_interior, Fin.append_left, Fin.snoc_last, pinnedCoordinates_zero]
  · refine Fin.lastCases ?_ (fun p => ?_) j
    · rw [Fin.succ_last, pinnedCoordinates_last]
      have hi : Fin.natAdd (a + 1) (Fin.last (b + 1)) = Fin.last (a + 1 + b + 1) :=
        Fin.ext (by simp [Nat.add_assoc])
      rw [hi, pinnedCoordinates_last]
    · have hi : Fin.natAdd (a + 1) p.castSucc.succ =
          (Fin.natAdd (a + 1) p).succ.castSucc := Fin.ext (by simp [Nat.add_assoc])
      rw [hi, pinnedCoordinates_interior, Fin.append_right, ← Fin.castSucc_succ,
        pinnedCoordinates_interior]

private noncomputable def heatChain {n : ℕ} (τ q : Fin (n + 2) → ℝ)
    (hτ : StrictMono τ) : ℝ :=
  ∏ i : Fin (n + 1),
    G ⟨τ i.succ - τ i.castSucc, sub_pos.mpr (hτ Fin.castSucc_lt_succ)⟩
      (q i.succ - q i.castSucc)

private theorem heatChain_cast {n m : ℕ} (h : n = m) (τ q : Fin (n + 2) → ℝ)
    (hτ : StrictMono τ) (hcast : StrictMono (τ ∘ Fin.cast (congrArg (· + 2) h.symm))) :
    heatChain (τ ∘ Fin.cast (congrArg (· + 2) h.symm))
      (q ∘ Fin.cast (congrArg (· + 2) h.symm)) hcast = heatChain τ q hτ := by
  subst m
  rfl

private theorem pinnedCoordinates_cast {n m : ℕ} (h : n = m) (s t : ℝ) (w : Fin n → ℝ) :
    pinnedCoordinates s t w ∘ Fin.cast (congrArg (· + 2) h.symm) =
      pinnedCoordinates s t (w ∘ Fin.cast h.symm) := by
  subst m
  rfl

private theorem heatChain_append {a b : ℕ} (s c t y z x : ℝ)
    (lτ : Fin a → ℝ) (rτ : Fin b → ℝ) (lq : Fin a → ℝ) (rq : Fin b → ℝ)
    (hτ : StrictMono (pinnedCoordinates s t (Fin.append (Fin.snoc lτ c) rτ)))
    (hlτ : StrictMono (pinnedCoordinates s c lτ)) (hrτ : StrictMono (pinnedCoordinates c t rτ)) :
    heatChain (pinnedCoordinates s t (Fin.append (Fin.snoc lτ c) rτ))
      (pinnedCoordinates y x (Fin.append (Fin.snoc lq z) rq)) hτ =
    heatChain (pinnedCoordinates s c lτ) (pinnedCoordinates y z lq) hlτ *
      heatChain (pinnedCoordinates c t rτ) (pinnedCoordinates z x rq) hrτ := by
  -- Split the segment factors where the two padded tuples share the cut coordinate.
  simp only [heatChain, G]
  let F (i : Fin ((a + 1) + (b + 1))) :=
    heat (pinnedCoordinates s t (Fin.append (Fin.snoc lτ c) rτ) i.succ -
      pinnedCoordinates s t (Fin.append (Fin.snoc lτ c) rτ) i.castSucc)
      (pinnedCoordinates y x (Fin.append (Fin.snoc lq z) rq) i.succ -
        pinnedCoordinates y x (Fin.append (Fin.snoc lq z) rq) i.castSucc)
  change (∏ i, F i) = _
  rw [Fin.prod_univ_add F]
  dsimp only [F]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hs : (Fin.castAdd (b + 1) i).succ =
        (⟨i.succ.val, by omega⟩ : Fin (a + 1 + b + 2)) := Fin.ext rfl
    have hp : (Fin.castAdd (b + 1) i).castSucc =
        (⟨i.castSucc.val, by omega⟩ : Fin (a + 1 + b + 2)) := Fin.ext rfl
    rw [hs, hp, pinned_append_snoc_left, pinned_append_snoc_left,
      pinned_append_snoc_left, pinned_append_snoc_left]
  · apply Finset.prod_congr rfl
    intro i _
    have hs : (Fin.natAdd (a + 1) i).succ = Fin.natAdd (a + 1) i.succ :=
      Fin.ext (by simp [Nat.add_assoc])
    have hp : (Fin.natAdd (a + 1) i).castSucc = Fin.natAdd (a + 1) i.castSucc := Fin.ext rfl
    rw [hs, hp, pinned_append_snoc_right, pinned_append_snoc_right,
      pinned_append_snoc_right, pinned_append_snoc_right]

private theorem gridHeatWeight_append (ε : Ioi (0 : ℝ)) (s t : ℝ) (k : ℤ)
    (hsk : s < k * (ε : ℝ)) (hkt : k * (ε : ℝ) < t) :
    let c := (k : ℝ) * (ε : ℝ)
    let L := interiorMeshIndices ε s ⟨c, hsk⟩
    let R := interiorMeshIndices ε c ⟨t, hkt⟩
    let M := interiorMeshIndices ε s ⟨t, hsk.trans hkt⟩
    ∃ hcard : M.card = L.card + 1 + R.card,
      ∀ (y z x : ℝ) (u : Fin L.card → ℝ) (v : Fin R.card → ℝ),
        gridHeatWeight ε s ⟨t, hsk.trans hkt⟩ y x
            (Fin.append (Fin.snoc u z) v ∘ Fin.cast hcard) =
          gridHeatWeight ε s ⟨c, hsk⟩ y z u * gridHeatWeight ε c ⟨t, hkt⟩ z x v := by
  dsimp only
  let c := (k : ℝ) * (ε : ℝ)
  let L := interiorMeshIndices ε s ⟨c, hsk⟩
  let R := interiorMeshIndices ε c ⟨t, hkt⟩
  let M := interiorMeshIndices ε s ⟨t, hsk.trans hkt⟩
  obtain ⟨hM, hk, hdisj⟩ := meshIndices_insert_cut ε s t k hsk hkt
  change M = insert k (L ∪ R) at hM
  change k ∉ L ∪ R at hk
  change Disjoint L R at hdisj
  have hcard : M.card = L.card + 1 + R.card := by
    rw [hM, Finset.card_insert_of_notMem hk, Finset.card_union_of_disjoint hdisj]
    omega
  refine ⟨hcard, ?_⟩
  have hL j (hj : j ∈ L) : j < k := by
    have hjc := ((mem_interiorMeshIndices j).1 hj).2
    exact Int.cast_lt.mp ((mul_lt_mul_iff_of_pos_right ε.property).mp hjc)
  have hR j (hj : j ∈ R) : k < j := by
    have hcj := ((mem_interiorMeshIndices j).1 hj).1
    exact Int.cast_lt.mp ((mul_lt_mul_iff_of_pos_right ε.property).mp hcj)
  -- All indices before k precede k, and all indices after k follow it.
  have horder := meshOrder_append hL hR hM hcard
  let lτ := fun i => (L.orderEmbOfFin rfl i : ℝ) * ε
  let rτ := fun i => (R.orderEmbOfFin rfl i : ℝ) * ε
  have htimes : gridTimes ε s ⟨t, hsk.trans hkt⟩ ∘
      Fin.cast (congrArg (· + 2) hcard.symm) =
      pinnedCoordinates s t (Fin.append (Fin.snoc lτ c) rτ) := by
    unfold gridTimes
    rw [pinnedCoordinates_cast hcard]
    congr 1
    funext i
    have hi : (M.orderEmbOfFin rfl) (Fin.cast hcard.symm i) =
        M.orderEmbOfFin hcard i := by
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
    change (↑(M.orderEmbOfFin rfl (Fin.cast hcard.symm i)) : ℝ) * ε = _
    rw [hi, congrFun horder i]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, c]
      · simp only [Fin.snoc_castSucc, lτ]
    · simp only [Fin.append_right, rτ]
  have hlτ : StrictMono (pinnedCoordinates s c lτ) := gridTimes_strictMono ε s ⟨c, hsk⟩
  have hrτ : StrictMono (pinnedCoordinates c t rτ) := gridTimes_strictMono ε c ⟨t, hkt⟩
  have hτ := gridTimes_strictMono ε s ⟨t, hsk.trans hkt⟩
  have hcast : StrictMono (gridTimes ε s ⟨t, hsk.trans hkt⟩ ∘
      Fin.cast (congrArg (· + 2) hcard.symm)) := hτ.comp (Fin.cast_strictMono _)
  have hτsplit := htimes ▸ hcast
  intro y z x u v
  change heatChain (gridTimes ε s ⟨t, hsk.trans hkt⟩)
      (pinnedCoordinates y x (Fin.append (Fin.snoc u z) v ∘ Fin.cast hcard)) hτ =
    heatChain (pinnedCoordinates s c lτ) (pinnedCoordinates y z u) hlτ *
      heatChain (pinnedCoordinates c t rτ) (pinnedCoordinates z x v) hrτ
  rw [← heatChain_cast hcard _ _ hτ hcast, pinnedCoordinates_cast hcard]
  have hcoords : (Fin.append (Fin.snoc u z) v ∘ Fin.cast hcard) ∘ Fin.cast hcard.symm =
      Fin.append (Fin.snoc u z) v := by
    funext i
    simp
  rw [hcoords]
  simpa only [heatChain, G, htimes] using
    heatChain_append s c t y z x lτ rτ u v hτsplit hlτ hrτ

private def cutIndex (a b : ℕ) : PUnit.{1} ⊕ (Fin a ⊕ Fin b) ≃ Fin (a + 1 + b) :=
  (Equiv.sumAssoc PUnit.{1} (Fin a) (Fin b)).symm.trans
    ((Equiv.sumCongr ((Equiv.sumComm PUnit.{1} (Fin a)).trans
      ((Equiv.optionEquivSumPUnit (Fin a)).symm.trans (finSuccEquiv' (Fin.last a)).symm))
      (Equiv.refl (Fin b))).trans finSumFinEquiv)

private theorem cutIndex_left {a b : ℕ} (i : Fin a) :
    cutIndex a b (.inr (.inl i)) = Fin.castAdd b i.castSucc := by
  simp [cutIndex, Fin.succAbove_last]

private theorem positiveOrthant_measure (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (positiveOrthant n) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0)) := by
  have hs : positiveOrthant n = univ.pi (fun _ : Fin n => Ioi (0 : ℝ)) := by
    ext w
    simp [positiveOrthant]
  rw [hs, volume_pi]
  exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => Ioi 0)

private theorem measurePreserving_append_cut {a b n : ℕ} (hcard : n = a + 1 + b) :
    ∃ e : ℝ × ((Fin a → ℝ) × (Fin b → ℝ)) ≃ᵐ (Fin n → ℝ),
      MeasurePreserving e
        (((volume : Measure ℝ).restrict (Ioi 0)).prod
          (((volume : Measure (Fin a → ℝ)).restrict (positiveOrthant a)).prod
            ((volume : Measure (Fin b → ℝ)).restrict (positiveOrthant b))))
        (volume.restrict (positiveOrthant n)) ∧
      ∀ z u v, e (z, u, v) = Fin.append (Fin.snoc u z) v ∘ Fin.cast hcard := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let d := (cutIndex a b).trans (finCongr hcard.symm)
  let e₁ := (MeasurableEquiv.piUnique (fun _ : PUnit.{1} => ℝ)).symm
  let e₂ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm
  let e₃ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : PUnit.{1} ⊕ (Fin a ⊕ Fin b) => ℝ)).symm
  let e₄ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) d
  refine ⟨((e₁.prodCongr e₂).trans e₃).trans e₄, ?_, ?_⟩
  · -- On the positive orthant every coordinate has Lebesgue measure restricted to Ioi 0.
    rw [positiveOrthant_measure, positiveOrthant_measure, positiveOrthant_measure]
    exact (measurePreserving_piCongrLeft (fun _ => μ) d).comp
      ((measurePreserving_sumPiEquivProdPi_symm (fun _ => μ)).comp
        (((measurePreserving_piUnique (fun _ : PUnit.{1} => μ)).symm _).prod
          (measurePreserving_sumPiEquivProdPi_symm (fun _ => μ))))
  · intro z u v
    funext i
    obtain ⟨j, rfl⟩ := d.surjective i
    change e₄ (e₃ (e₁ z, e₂ (u, v))) (d j) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have hd : Fin.cast hcard (d j) = cutIndex a b j := by
      apply Fin.ext
      rfl
    change _ = Fin.append (Fin.snoc u z) v (Fin.cast hcard (d j))
    rw [hd]
    rcases j with ⟨⟩ | (j | j)
    · change z = Fin.append (Fin.snoc u z) v (Fin.castAdd b (Fin.last a))
      rw [Fin.append_left, Fin.snoc_last]
    · change u j = Fin.append (Fin.snoc u z) v (cutIndex a b (.inr (.inl j)))
      rw [cutIndex_left, Fin.append_left, Fin.snoc_castSucc]
    · change v j = Fin.append (Fin.snoc u z) v (Fin.natAdd (a + 1) j)
      rw [Fin.append_right]

private theorem integral_cut_product {Z U V W : Type*} [MeasurableSpace Z]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure Z} {ν : Measure U} {ρ : Measure V} {σ : Measure W}
    [SFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (e : Z × (U × V) ≃ᵐ W) (he : MeasurePreserving e (μ.prod (ν.prod ρ)) σ)
    (weight : W → ℝ) (hweight : Integrable weight σ) (A : Z → U → ℝ) (B : Z → V → ℝ)
    (hsplit : ∀ z u v, weight (e (z, u, v)) = A z u * B z v) :
    let f := fun z => (∫ v, B z v ∂ρ) * (∫ u, A z u ∂ν)
    Integrable f μ ∧ (∫ z, f z ∂μ) = ∫ w, weight w ∂σ := by
  let F := fun p : Z × (U × V) => A p.1 p.2.1 * B p.1 p.2.2
  -- The split product inherits integrability from the full mesh integral.
  have hF : weight ∘ e = F := by
    funext p
    exact hsplit p.1 p.2.1 p.2.2
  have hFi : Integrable F (μ.prod (ν.prod ρ)) := by
    rw [← hF]
    exact (he.integrable_comp_emb e.measurableEmbedding).2 hweight
  -- At each cut position the inner integral factors into the two mesh integrals.
  have hinner (z : Z) : (∫ p, F (z, p) ∂(ν.prod ρ)) = (∫ v, B z v ∂ρ) * (∫ u, A z u ∂ν) := by
    rw [mul_comm]
    exact integral_prod_mul (A z) (B z)
  refine ⟨hFi.integral_prod_left.congr (ae_of_all _ (fun z => hinner z)), ?_⟩
  calc
    _ = ∫ p, F p ∂(μ.prod (ν.prod ρ)) := by
      rw [integral_prod F hFi]
      simp_rw [fun z => hinner z]
    _ = _ := by
      rw [← hF]
      exact he.integral_comp' (f := e) weight

/-- Composition across a strictly interior mesh cut in S,
`eq:Geps+KC`, with the strict inequalities of KS-E41. -/
theorem GPlusGrid_comp_provider (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (k : ℤ)
    (hsk : s < k * (ε : ℝ)) (hkt : k * (ε : ℝ) < t) :
    ∃ hLeft : ∀ z, IntegrableOn (gridHeatWeight ε (k * (ε : ℝ)) ⟨t, hkt⟩ z x) (positiveOrthant _),
    ∃ hRight : ∀ z, IntegrableOn (gridHeatWeight ε s ⟨k * (ε : ℝ), hsk⟩ y z) (positiveOrthant _),
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hsk.trans hkt⟩ y x) (positiveOrthant _),
      let f := fun z => GPlusGrid ε t x (k * (ε : ℝ)) z hkt (hLeft z) *
        GPlusGrid ε (k * (ε : ℝ)) z s y hsk (hRight z)
      IntegrableOn f (Ioi 0) ∧
        (∫ z in Ioi 0, f z) = GPlusGrid ε t x s y (hsk.trans hkt) h := by
  let c := (k : ℝ) * (ε : ℝ)
  -- Free heat convolution supplies integrability on each positive orthant.
  have hLeft z := gridHeatWeight_integrableOn ε c ⟨t, hkt⟩ z x
  have hRight z := gridHeatWeight_integrableOn ε s ⟨c, hsk⟩ y z
  have h := gridHeatWeight_integrableOn ε s ⟨t, hsk.trans hkt⟩ y x
  refine ⟨hLeft, hRight, h, ?_⟩
  -- Split at the position at time c, preserving restricted Lebesgue measure.
  obtain ⟨hcard, hsplit⟩ := gridHeatWeight_append ε s t k hsk hkt
  obtain ⟨e, he, he_apply⟩ := measurePreserving_append_cut hcard
  exact integral_cut_product e he _ h _ _ fun z u v => by
    rw [he_apply]
    exact hsplit y z x u v

end PathLaws.KS

end
