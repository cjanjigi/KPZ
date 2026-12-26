module

public import PathLaws.Whittaker.Defs

@[expose] public section

open MeasureTheory PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal

namespace PathLaws.Whittaker

noncomputable section

/-- Reflection and the recurrence relation identify the two ordered reciprocal Gamma
factors.  The case `x = 0` is the value on a collision wall. -/
private theorem sklyanin_gamma_pair (x : ℝ) :
    (Complex.Gamma ((x : ℂ) * Complex.I) *
        Complex.Gamma (((-x : ℝ) : ℂ) * Complex.I))⁻¹ =
      ((x * Real.sinh (Real.pi * x) / Real.pi : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · subst x
    simp
  let z : ℂ := (x : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    dsimp [z]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have hnegz : -z ≠ 0 := neg_ne_zero.mpr hz
  have hrec : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
    have h := Complex.Gamma_add_one (-z) hnegz
    convert h using 1; ring_nf
  have hs_real : Real.sinh (Real.pi * x) ≠ 0 := by
    intro h
    have hpix : Real.pi * x = 0 := Real.sinh_eq_zero.mp h
    rcases mul_eq_zero.mp hpix with hpi | hx'
    · exact Real.pi_ne_zero hpi
    · exact hx hx'
  have hsin :
      Complex.sin ((Real.pi : ℂ) * z) =
        Complex.I * ((Real.sinh (Real.pi * x) : ℝ) : ℂ) := by
    have harg :
        (Real.pi : ℂ) * z = (((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      push_cast
      ring
    rw [harg, Complex.sin_mul_I]
    simp [mul_comm]
  have hs : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    rw [hsin]
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hs_real)
  have hprod :
      z * Complex.sin ((Real.pi : ℂ) * z) *
          (Complex.Gamma z * Complex.Gamma (-z)) = -(Real.pi : ℂ) := by
    calc
      z * Complex.sin ((Real.pi : ℂ) * z) *
          (Complex.Gamma z * Complex.Gamma (-z)) =
          -Complex.sin ((Real.pi : ℂ) * z) *
            (Complex.Gamma z * Complex.Gamma (1 - z)) := by
        rw [hrec]
        ring
      _ = -Complex.sin ((Real.pi : ℂ) * z) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
        rw [Complex.Gamma_mul_Gamma_one_sub]
      _ = -(Real.pi : ℂ) := by
        field_simp [hs]
  have hzs :
      z * Complex.sin ((Real.pi : ℂ) * z) =
        -((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) := by
    rw [hsin]
    calc
      z * (Complex.I * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) =
          (x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ) *
            (Complex.I * Complex.I) := by
        dsimp [z]
        ring
      _ = -((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) := by
        rw [Complex.I_mul_I]
        ring
  rw [hzs] at hprod
  have hmain :
      ((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) *
          (Complex.Gamma z * Complex.Gamma (-z)) = (Real.pi : ℂ) := by
    calc
      ((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) *
          (Complex.Gamma z * Complex.Gamma (-z)) =
          -((-((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ))) *
            (Complex.Gamma z * Complex.Gamma (-z))) := by ring
      _ = -(-(Real.pi : ℂ)) := by rw [hprod]
      _ = (Real.pi : ℂ) := by ring
  have hden :
      (x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hx)
      (Complex.ofReal_ne_zero.mpr hs_real)
  have hP :
      Complex.Gamma z * Complex.Gamma (-z) =
        (Real.pi : ℂ) /
          ((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) := by
    apply (eq_div_iff hden).2
    calc
      (Complex.Gamma z * Complex.Gamma (-z)) *
          ((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) =
          ((x : ℂ) * ((Real.sinh (Real.pi * x) : ℝ) : ℂ)) *
            (Complex.Gamma z * Complex.Gamma (-z)) := by ring
      _ = (Real.pi : ℂ) := hmain
  have hneg : -z = (((-x : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    push_cast
    ring
  rw [hneg] at hP
  dsimp [z] at hP
  rw [hP, inv_div]
  push_cast; ring

/-- Split the off-diagonal product into the two triangles and transpose one of them. -/
private theorem fin_prod_erase_eq_prod_lt_pair {n : ℕ} {β : Type*} [CommMonoid β]
    (f : Fin n → Fin n → β) :
    (∏ j, ∏ k ∈ Finset.univ.erase j, f j k) =
      ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (f j k * f k j) := by
  have hrow (j : Fin n) :
      (∏ k ∈ Finset.univ.erase j, f j k) =
        (∏ k ∈ Finset.univ.filter (j < ·), f j k) *
          ∏ k ∈ Finset.univ.filter (fun k => k < j), f j k := by
    have hset :
        Finset.univ.erase j =
          Finset.univ.filter (j < ·) ∪
            Finset.univ.filter (fun k => k < j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_filter, true_and]
      constructor
      · intro h
        rcases lt_trichotomy j k with hjk | hjk | hkj
        · exact Or.inl hjk
        · exact (h hjk.symm).elim
        · exact Or.inr hkj
      · intro h
        rcases h with hjk | hkj
        · exact ne_of_gt hjk
        · exact ne_of_lt hkj
    have hdisj :
        Disjoint (Finset.univ.filter (j < ·))
          (Finset.univ.filter (fun k => k < j)) := by
      apply Finset.disjoint_left.2
      intro k hjk hkj
      exact (lt_asymm (Finset.mem_filter.mp hjk).2)
        (Finset.mem_filter.mp hkj).2
    rw [hset, Finset.prod_union hdisj]
  have hswap :
      (∏ j, ∏ k ∈ Finset.univ.filter (fun k => k < j), f j k) =
        ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), f k j := by
    simp only [Finset.prod_filter]
    rw [Finset.prod_comm]
  calc
    (∏ j, ∏ k ∈ Finset.univ.erase j, f j k) =
        ∏ j, ((∏ k ∈ Finset.univ.filter (j < ·), f j k) *
          ∏ k ∈ Finset.univ.filter (fun k => k < j), f j k) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hrow j
    _ = (∏ j, ∏ k ∈ Finset.univ.filter (j < ·), f j k) *
        (∏ j, ∏ k ∈ Finset.univ.filter (fun k => k < j), f j k) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ j, ∏ k ∈ Finset.univ.filter (j < ·), f j k) *
        (∏ j, ∏ k ∈ Finset.univ.filter (j < ·), f k j) := by
      rw [hswap]
    _ = ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (f j k * f k j) := by
      simp only [Finset.prod_mul_distrib]

/-- Reflection pairs the Gamma factors of Kozlowski's `definition mesure Sklyanin`. -/
theorem sklyanin_density_pair (N : ℕ) (a : TodaState N) :
    sklyaninDensity N a = (↑(rho a / ((N + 1).factorial * (2 * Real.pi)^(N + 1))) : ℂ) := by
  -- Reflection and recurrence pair each pair of ordered Gamma factors.
  have hpair₀ (j k : Fin (N + 1)) :
      (Complex.Gamma (Complex.I * (((a j - a k : ℝ) : ℂ))) *
          Complex.Gamma (Complex.I * (((a k - a j : ℝ) : ℂ))))⁻¹ =
        (((a k - a j) * Real.sinh (Real.pi * (a k - a j)) / Real.pi : ℝ) : ℂ) := by
    have h := sklyanin_gamma_pair (a k - a j)
    have h₁ :
        Complex.I * (((a j - a k : ℝ) : ℂ)) =
          ((-(a k - a j) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
    have h₂ :
        Complex.I * (((a k - a j : ℝ) : ℂ)) =
          ((a k - a j : ℝ) : ℂ) * Complex.I := by
      ring
    rw [h₁, h₂]
    simpa only [mul_comm] using h
  have hpair (j k : Fin (N + 1)) :
      (Complex.Gamma (Complex.I * (((a j - a k : ℝ) : ℂ))))⁻¹ *
          (Complex.Gamma (Complex.I * (((a k - a j : ℝ) : ℂ))))⁻¹ =
        (((a k - a j) * Real.sinh (Real.pi * (a k - a j)) / Real.pi : ℝ) : ℂ) := by
    simpa only [mul_inv_rev, mul_comm] using hpair₀ j k
  have hprod :
      (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.filter (j < ·),
        (Complex.Gamma (Complex.I * (((a j - a k : ℝ) : ℂ))))⁻¹ *
          (Complex.Gamma (Complex.I * (((a k - a j : ℝ) : ℂ))))⁻¹) =
        ∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.filter (j < ·),
          (((a k - a j) * Real.sinh (Real.pi * (a k - a j)) / Real.pi : ℝ) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    apply Finset.prod_congr rfl
    intro k hk
    exact hpair j k
  -- Split the ordered off-diagonal product into its two triangular halves.
  have hcomb := fin_prod_erase_eq_prod_lt_pair
    (fun j k : Fin (N + 1) =>
      (Complex.Gamma (Complex.I * (((a j - a k : ℝ) : ℂ))))⁻¹)
  unfold sklyaninDensity
  rw [hcomb, hprod]
  unfold rho
  push_cast
  ring

/-- The paired factors in Astra §1 give a continuous density across the collision walls. -/
private theorem rho_continuous (N : ℕ) :
    Continuous (fun a : TodaState N => rho a) := by
  unfold rho
  fun_prop

/-- The paired factors in Astra §1 are invariant under simultaneous negation. -/
private theorem rho_neg {N : ℕ} (a : TodaState N) : rho (-a) = rho a := by
  unfold rho
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  have hdiff : (-a) k - (-a) j = -(a k - a j) := by
    change -a k - -a j = _
    ring
  rw [hdiff, mul_neg, Real.sinh_neg, neg_mul_neg]

/-- Permuting coordinates reindexes the ordered pairs in Kozlowski's
`definition mesure Sklyanin`. -/
private theorem sklyanin_density_perm {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (a : TodaState N) : sklyaninDensity N (fun i => a (σ i)) = sklyaninDensity N a := by
  let f (j k : Fin (N + 1)) := (Complex.Gamma (Complex.I * ↑(a j - a k)))⁻¹
  have hreindex :
      (∏ j, ∏ k ∈ Finset.univ.erase j, f (σ j) (σ k)) =
        ∏ j, ∏ k ∈ Finset.univ.erase j, f j k := by
    refine Fintype.prod_equiv σ _ _ fun j => ?_
    apply Finset.prod_equiv σ
    · intro k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact σ.injective.ne_iff.symm
    · intro k _
      rfl
  unfold sklyaninDensity
  exact congrArg (fun p => _ * p) hreindex

/-- Finiteness on compact sets and spectral reflection and permutation invariance of the
measure in Kozlowski's `definition mesure Sklyanin`. -/
theorem sklyanin_measure_properties (N : ℕ) :
    SigmaFinite (sklyaninMeasure N) ∧
      (∀ K : Set (TodaState N), IsCompact K → sklyaninMeasure N K < ∞) ∧
      MeasurePreserving (fun a : TodaState N => -a) (sklyaninMeasure N) (sklyaninMeasure N) ∧
      ∀ σ : Equiv.Perm (Fin (N + 1)),
        MeasurePreserving (fun a : TodaState N => fun i => a (σ i))
          (sklyaninMeasure N) (sklyaninMeasure N) := by
  let d (a : TodaState N) := (sklyaninDensity N a).re
  -- The paired formula makes the real weight continuous on the entire spectral space.
  have hd_pair (a : TodaState N) :
      d a = rho a / ((N + 1).factorial * (2 * Real.pi)^(N + 1)) := by
    dsimp [d]
    rw [sklyanin_density_pair, Complex.ofReal_re]
  have hd : Continuous d := by
    simp only [show d = _ from funext hd_pair]
    exact (rho_continuous N).div_const _
  -- A finite real weight over sigma-finite Lebesgue measure gives sigma-finiteness.
  have hσfinite : SigmaFinite (sklyaninMeasure N) := by
    unfold sklyaninMeasure
    infer_instance
  -- On a compact set the continuous density is integrable against Lebesgue measure.
  have hcompact (K : Set (TodaState N)) (hK : IsCompact K) : sklyaninMeasure N K < ∞ := by
    have hi : IntegrableOn d K volume := hd.continuousOn.integrableOn_compact hK
    change volume.withDensity (fun a => ENNReal.ofReal (d a)) K < ∞
    rw [withDensity_apply _ hK.measurableSet]
    exact hi.lintegral_lt_top
  -- A volume-preserving map that fixes the density preserves the weighted measure.
  have hpreserve (T : TodaState N → TodaState N) (hT : MeasurePreserving T volume volume)
      (hinv : ∀ a, d (T a) = d a) : MeasurePreserving T (sklyaninMeasure N) (sklyaninMeasure N) := by
    refine ⟨hT.measurable, Measure.ext fun s hs => ?_⟩
    change Measure.map T (volume.withDensity (fun a => ENNReal.ofReal (d a))) s =
      volume.withDensity (fun a => ENNReal.ofReal (d a)) s
    rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
      withDensity_apply _ hs]
    simpa only [hinv] using hT.setLIntegral_comp_preimage hs hd.measurable.ennreal_ofReal
  refine ⟨hσfinite, hcompact, ?_, ?_⟩
  · -- Reflection preserves volume and fixes each paired factor.
    apply hpreserve _ (Measure.measurePreserving_neg volume)
    intro a
    rw [hd_pair, hd_pair, rho_neg]
  · -- Coordinate permutations preserve product volume and reindex the Gamma factors.
    intro σ
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => ℝ) σ.symm
    have he : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin (N + 1) => ℝ) σ.symm
    have he_apply (a : TodaState N) : e a = fun i => a (σ i) := by
      funext i
      simpa only [Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (N + 1) => ℝ)
          σ.symm a (σ i))
    apply hpreserve _
    · have he_fun : (e : TodaState N → TodaState N) = (fun a i => a (σ i)) :=
        funext he_apply
      rw [← he_fun]
      exact he
    · intro a
      dsimp [d]
      rw [sklyanin_density_perm]

end
end PathLaws.Whittaker
