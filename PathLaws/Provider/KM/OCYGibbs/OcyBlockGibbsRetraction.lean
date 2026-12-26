module
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import PathLaws.Polymer.OCY.TodaDoobInteriorBlockBridge

/-! Pullback of the finite interior block tilt to the full positive-time exterior. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- The selected exterior pieces and complementary positive-time paths. -/
abbrev FullBlockReadout {n : ℕ} (I : Finset (Fin n)) (a b : ℝ) :=
  (({i // i ∈ I} → C({t : PositiveTime // t.1 ≤ a}, ℝ)) ×
    ({i // i ∈ I} → C({t : PositiveTime // b ≤ t.1}, ℝ))) ×
      ({i // i ∉ I} → C(PositiveTime, ℝ))

/-- Endpoints read from the selected exterior paths. -/
def fullBlockEndpoints {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b)
    (o : FullBlockReadout I a b) : {i // i ∈ I} → ℝ × ℝ :=
  fun i => (o.1.1 i ⟨⟨a, ha⟩, le_rfl⟩,
    o.1.2 i ⟨⟨b, ha.trans (show (a : ℝ) < b from hab)⟩, le_rfl⟩)

private theorem measurable_fullBlockEndpoints {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b) :
    Measurable (fullBlockEndpoints I ha hab) := by
  -- Endpoint evaluation is measurable on each coordinate path.
  apply Measurable.of_eval
  intro i
  exact ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_fst))).prodMk
    ((ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp
    (measurable_snd.comp measurable_fst)))


/-- Assemble proposed selected paths with observed complementary paths. -/
def fullBlockWindowPaths {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (o : FullBlockReadout I a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (i : Fin (N + 1)) :
    InteriorBlockWindow a b :=
  if hi : i ∈ I then z ⟨i, hi⟩ else
    ⟨fun u => o.2 ⟨i, hi⟩ ⟨u.1, ha.trans_le u.2.1⟩, by fun_prop⟩


/-- Sum of Toda bonds incident to the selected block. -/
noncomputable def fullBlockPotential {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (o : FullBlockReadout I a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then
    Real.exp (fullBlockWindowPaths I ha o z i.succ u - fullBlockWindowPaths I ha o z i.castSucc u) else 0


local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
local instance (a : ℝ) : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
  (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
local instance (b : ℝ) : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
  (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
local instance (a b : ℝ≥0) : LocallyCompactSpace (InteriorBlockExterior b a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

private def complementaryTime {a b : ℝ≥0} (ha : 0 < (a : ℝ))
    (u : Icc (0 : ℝ) (b : ℝ)) : PositiveTime :=
  ⟨max (a : ℝ) u.1, ha.trans_le (le_max_left _ _)⟩

private noncomputable def fullBlockToInterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b)
    (o : FullBlockReadout I a b) : InteriorBlockObservation I b a b :=
  (fun i => ⟨fun u =>
    (fullBlockEndpoints I ha hab o i).1 +
      (((u.1 : ℝ) - a) / ((b : ℝ) - a)) *
        ((fullBlockEndpoints I ha hab o i).2 - (fullBlockEndpoints I ha hab o i).1),
    by fun_prop⟩,
    fun i => ⟨fun u => o.2 i (complementaryTime ha u), by
      apply (o.2 i).continuous.comp
      exact (continuous_const.max continuous_subtype_val).subtype_mk _⟩)

private theorem measurable_fullBlockToInterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b) :
    Measurable (fullBlockToInterior I ha hab) := by
  -- The affine path evaluates as a linear combination of the measured endpoints.
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_)
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    have he := (measurable_pi_apply i).comp (measurable_fullBlockEndpoints I ha hab)
    exact he.fst.add (measurable_const.mul (he.snd.sub he.fst))
  · -- Complementary paths are evaluated at the fixed positive time max a u.
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (complementaryTime ha u)).comp
      ((measurable_pi_apply i).comp measurable_snd)

private theorem fullBlockToInterior_endpoints {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b) (o : FullBlockReadout I a b) :
    interiorBlockEndpoints hab le_rfl (fullBlockToInterior I ha hab o) =
      fullBlockEndpoints I ha hab o := by
  -- The affine coefficients at a and b are zero and one, respectively.
  have hne := sub_ne_zero.mpr (ne_of_gt (show (a : ℝ) < b from hab))
  funext i
  apply Prod.ext
  · simp [interiorBlockEndpoints, fullBlockToInterior]
  · simp [interiorBlockEndpoints, fullBlockToInterior, hne]

private theorem fullBlockToInterior_potential {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b) (o : FullBlockReadout I a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (u : Icc (a : ℝ) (b : ℝ)) :
    interiorBlockPotential le_rfl (fullBlockToInterior I ha hab o) z u =
      fullBlockPotential I ha o z u := by
  -- Selected coordinates are sampled; the time clamp fixes every point of the window.
  have hpaths (i : Fin (N + 1)) :
      interiorBlockWindowPaths le_rfl (fullBlockToInterior I ha hab o) z i u =
        fullBlockWindowPaths I ha o z i u := by
    by_cases hi : i ∈ I
    · simp only [interiorBlockWindowPaths, fullBlockWindowPaths, dite_eq_left hi]
    · simp only [interiorBlockWindowPaths, fullBlockWindowPaths, dite_eq_right hi,
        fullBlockToInterior, ContinuousMap.coe_mk]
      congr 1
      exact Subtype.ext (max_eq_right u.2.1)
  -- Every incident bond therefore has the same difference and exponential.
  simp only [interiorBlockPotential, fullBlockPotential, hpaths]

/-- The full block potential is integrable and its weight is measurable by retraction from
`interior_block_weight_data`. -/
theorem full_block_weight_data {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b) :
    (∀ o z, Integrable (fullBlockPotential I ha o z)
      (volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))) ∧
    Measurable (Function.uncurry (fun o z => Real.exp (-(∫ u,
      fullBlockPotential I ha o z u ∂volume.comap
        (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))))) := by
  refine ⟨?_, ?_⟩
  · intro o z
    have hi := (interior_block_weight_data I (a := a) (le_refl b)).1
      (fullBlockToInterior I ha hab o) z
    rw [← funext (fullBlockToInterior_potential I ha hab o z)]
    exact hi
  · -- Compose the accepted finite weight with the measurable retraction.
    change Measurable (fun p : FullBlockReadout I a b ×
      ({i // i ∈ I} → InteriorBlockWindow a b) => Real.exp (-(∫ u,
        fullBlockPotential I ha p.1 p.2 u ∂volume.comap
          (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))))
    have hm := (interior_block_weight_data I (a := a) (le_refl b)).2.1.comp
      ((measurable_fullBlockToInterior I ha hab).comp measurable_fst |>.prodMk measurable_snd)
    -- The retracted incident potential agrees at each time.
    simpa only [Function.comp_def, Function.uncurry, fullBlockToInterior_potential] using hm

/-- Pull back the normalized finite kernel of `exists_interior_block_tilt`
along the measurable endpoint and complementary-path map, with potential
integrability from `interior_block_weight_data`. -/
theorem exists_full_block_kernel {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
    let ρ := fun o z => Real.exp (-(∫ u, fullBlockPotential I ha o z u ∂τ))
    let F := fun o => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
        (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
    (∀ o z, Integrable (fullBlockPotential I ha o z) τ) ∧
    ∃ B : Kernel (FullBlockReadout I a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel B ∧ ∀ o, Integrable (ρ o) (F o) ∧
        0 < (∫ z, ρ o z ∂F o) ∧
        B o = (ENNReal.ofReal (∫ z, ρ o z ∂F o))⁻¹ •
          (F o).withDensity (fun z => ENNReal.ofReal (ρ o z)) := by
  intro τ ρ F
  obtain ⟨B, hB, hformula, _⟩ := exists_interior_block_tilt N I W hab (le_refl b)
  let : IsMarkovKernel B := hB
  let M := fullBlockToInterior I ha hab
  let hM : Measurable M := measurable_fullBlockToInterior I ha hab
  refine ⟨(full_block_weight_data I ha hab).1, B.comap M hM, inferInstance, fun o => ?_⟩
  · -- The endpoint identity transports the product bridge law.
    have hep := fullBlockToInterior_endpoints I ha hab o
    have hf := hformula (M o)
    dsimp only at hf
    change interiorBlockEndpoints hab le_rfl (M o) = _ at hep
    rw [hep] at hf
    -- Equality of the incident potentials transports the weight and its fiber data.
    simp only [M, fullBlockToInterior_potential] at hf
    rw [Kernel.comap_apply B hM o]
    exact hf

end PathLaws.Polymer.OCY
