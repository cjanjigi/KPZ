module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.VShapeLimits.EvolvedPair

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory

private theorem weight_cancellation (a : ℝ) :
    (1 / ((Real.exp a + 1) / 2) +
      1 / ((Real.exp (-a) + 1) / 2)) / 2 = 1 := by
  have h : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  rw [Real.exp_neg]
  field_simp
  ring

private theorem decomposition_identity (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ)) :
    mixingV (decomposition θ f).1.1 (decomposition θ f).1.2 = f.1 := by
  apply Subtype.ext
  funext x
  change Real.log ((1 / 2 : ℝ) * Real.exp (f.1.1 x - Real.log ((Real.exp ((2 * θ.1) * x) + 1) / 2)) +
    (1 - (1 / 2 : ℝ)) * Real.exp (f.1.1 x - Real.log ((Real.exp ((-2 * θ.1) * x) + 1) / 2))) = f.1.1 x
  have h : (-2 * θ.1) * x = -((2 * θ.1) * x) := by ring
  rw [h]
  have hp : 0 < (Real.exp ((2 * θ.1) * x) + 1) / 2 := by positivity
  have hm : 0 < (Real.exp (-((2 * θ.1) * x)) + 1) / 2 := by positivity
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hp, Real.exp_log hm]
  have hc := weight_cancellation ((2 * θ.1) * x)
  have he : (1 / 2 : ℝ) * (Real.exp (f.1.1 x) / ((Real.exp ((2 * θ.1) * x) + 1) / 2)) +
      (1 - (1 / 2 : ℝ)) * (Real.exp (f.1.1 x) / ((Real.exp (-((2 * θ.1) * x)) + 1) / 2)) = Real.exp (f.1.1 x) := by
    calc
      _ = Real.exp (f.1.1 x) * ((1 / ((Real.exp ((2 * θ.1) * x) + 1) / 2) +
          1 / ((Real.exp (-((2 * θ.1) * x)) + 1) / 2)) / 2) := by ring
      _ = Real.exp (f.1.1 x) := by rw [hc]; ring
  rw [he, Real.log_exp]

/-- The physical evolution respects the V-shaped decomposition, by `eq:VAid` and
`prop:Vsolves` in Dunlap–Sørensen, `thm:whatcanyouconvergeto`. -/
theorem evolution_decomposition_provider (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ))
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (s t : ℝ) (hst : s ≤ t) :
    H (f.1, ⟨(s, t), hst⟩) =
      let p := evolvedPair H (decomposition θ f).1 s t hst
      mixingV p.1 p.2 := by
  -- The explicit initial pair reconstructs the V-shaped profile.
  rw [← decomposition_identity θ f]
  let p := (decomposition θ f).1
  change H (mixingV p.1 p.2, ⟨(s, t), hst⟩) =
    mixingV (H (p.1, ⟨(s, t), hst⟩)) (H (p.2, ⟨(s, t), hst⟩))
  -- Convolution is linear at positive times; on the diagonal use the initial value.
  rcases hst.lt_or_eq with hlt | rfl
  · symm
    apply Subtype.ext
    funext x
    have h1 := hH.2.1 p.1 s t hlt x
    have h2 := hH.2.1 p.2 s t hlt x
    have hm := hH.2.1 (mixingV p.1 p.2) s t hlt x
    change Real.log ((1 / 2 : ℝ) * Real.exp ((H (p.1, ⟨(s,t),hst⟩)).1 x) +
      (1 - 1 / 2 : ℝ) * Real.exp ((H (p.2, ⟨(s,t),hst⟩)).1 x)) = _
    rw [h1.2.2, h2.2.2, hm.2.2, Real.exp_log h1.2.1, Real.exp_log h2.2.1]
    congr 1
    have hi : (fun y => physicalGreen z t x s y hlt * Real.exp ((mixingV p.1 p.2).1 y)) =
        (fun y => (1 / 2 : ℝ) * (physicalGreen z t x s y hlt * Real.exp (p.1.1 y)) +
          (1 / 2 : ℝ) * (physicalGreen z t x s y hlt * Real.exp (p.2.1 y))) := by
      funext y
      change _ * Real.exp (Real.log ((1 / 2 : ℝ) * Real.exp (p.1.1 y) + (1 - 1 / 2 : ℝ) * Real.exp (p.2.1 y))) = _
      rw [Real.exp_log (by positivity)]
      ring
    rw [hi, integral_add (h1.1.const_mul _) (h2.1.const_mul _), integral_const_mul, integral_const_mul]
    ring
  · simp only [hH.1]

end PathLaws.KS
end
