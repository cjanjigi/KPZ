module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

noncomputable section

local notation "φ" => (Real.pi / 8)
local notation "κ" => Real.tan φ

private theorem contourAngle_pos : 0 < φ := by linarith [Real.pi_pos]

private theorem contourSlope_pos : 0 < κ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two contourAngle_pos (by linarith [Real.pi_pos])

private theorem contourSlope_lt_one : κ < 1 := by
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two contourAngle_pos.le
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem contourCos_pos : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem contourSin_pos : 0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi contourAngle_pos (by linarith [Real.pi_pos])

private theorem contour_coordinates (a t : ℝ) :
    (qLaplaceContour a t).1.re = a + Real.cos φ * |t| ∧
    |(qLaplaceContour a t).1.im| = Real.sin φ * |t| := by
  simp only [qLaplaceContour, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_sub, abs_neg, abs_mul, abs_of_pos contourSin_pos, and_self]

private theorem contour_norm_bounds (a t : ℝ) (ha : 0 ≤ a) :
    a ≤ ‖(qLaplaceContour a t).1‖ ∧ ‖(qLaplaceContour a t).1‖ ≤ a + 2 * |t| := by
  obtain ⟨hre, him⟩ := contour_coordinates a t
  have hcos : 0 ≤ Real.cos φ * |t| := mul_nonneg contourCos_pos.le (abs_nonneg t)
  constructor
  · calc
      a ≤ (qLaplaceContour a t).1.re := by rw [hre]; linarith
      _ ≤ ‖(qLaplaceContour a t).1‖ := Complex.re_le_norm _
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him, abs_of_nonneg (add_nonneg ha hcos)]
    have h₁ := mul_le_mul_of_nonneg_right (Real.cos_le_one φ) (abs_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_right (Real.sin_le_one φ) (abs_nonneg t)
    linarith only [h₁, h₂]

-- The open V in Astra §2A is described by this sector coordinate.
private def sectorCoordinate (u : ℂ) : ℝ := u.re - |u.im| / κ

private theorem sectorCoordinate_contour (a t : ℝ) :
    sectorCoordinate (qLaplaceContour a t).1 = a := by
  obtain ⟨hre, him⟩ := contour_coordinates a t
  have h : Real.sin φ * |t| / (Real.sin φ / Real.cos φ) = Real.cos φ * |t| := by
    rw [div_div_eq_mul_div, div_eq_iff contourSin_pos.ne']
    ring
  rw [sectorCoordinate, hre, him, Real.tan_eq_sin_div_cos, h, add_sub_cancel_right]

private theorem sectorCoordinate_mul_ofReal (a : ℝ) (u : ℂ) (ha : 0 ≤ a) :
    sectorCoordinate ((a : ℂ) * u) = a * sectorCoordinate u := by
  simp only [sectorCoordinate, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, mul_sub]

private theorem sectorCoordinate_le_add_norm (u v : ℂ) :
    sectorCoordinate u ≤ sectorCoordinate v + (1 + κ⁻¹) * ‖u - v‖ := by
  have hre : u.re - v.re ≤ ‖u - v‖ := by
    rw [← Complex.sub_re]
    exact Complex.re_le_norm _
  have him : |v.im| - |u.im| ≤ ‖u - v‖ := by
    calc
      |v.im| - |u.im| ≤ |v.im - u.im| := abs_sub_abs_le_abs_sub _ _
      _ = |(u - v).im| := by rw [Complex.sub_im, abs_sub_comm]
      _ ≤ ‖u - v‖ := Complex.abs_im_le_norm _
  have him' := div_le_div_of_nonneg_right him contourSlope_pos.le
  rw [sub_div] at him'
  simp only [sectorCoordinate, add_mul, one_mul, ← div_eq_inv_mul]
  linarith only [hre, him']

private theorem exp_neg_mul_one_add_le_one (x : ℝ) :
    Real.exp (-x) * (1 + x) ≤ 1 := by
  calc
    Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp x)
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem qWhittakerQ_half_le (ε : PositiveTime) (hε : ε.1 < 1 / 2) :
    1 / 2 ≤ (qWhittakerQ ε).1 := by
  change 1 / 2 ≤ Real.exp (-ε.1)
  linarith only [Real.add_one_le_exp (-ε.1), hε]

private theorem scaled_offset_eq (ε : PositiveTime) (r : ℝ) :
    bcfQScaledOffset ε r =
      2 + Real.log ‖(qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1‖ / ε.1 := by
  have hlog : Real.log (qWhittakerQ ε).1 = -ε.1 := by simp [qWhittakerQ]
  rw [bcfQScaledOffset, bcfQLogPoint, Complex.div_ofReal_re, Complex.log_re, hlog, div_neg,
    sub_neg_eq_add]

private theorem scaled_geometry_sizes (ε : PositiveTime) (hε : ε.1 < 1 / 2) (r : ℝ) :
    let R := bcfQScaledOffset ε r
    let d := bcfQScaledHeight ε r
    1 ≤ R ∧ 0 < d ∧ d ≤ κ / 4 ∧
      R ≤ max 4 (8 / κ) * (1 + |r|) ∧ d⁻¹ ≤ max 4 (8 / κ) * (1 + |r|) := by
  let q := qWhittakerQ ε
  let M := ‖(qLaplaceContour q.1 (ε.1 * r)).1‖
  let C : ℝ := max 4 (8 / κ)
  have hhalf : 1 / 2 ≤ q.1 := qWhittakerQ_half_le ε hε
  -- The V gives both a lower radius and a linear upper bound.
  obtain ⟨hM, hM'⟩ := contour_norm_bounds q.1 (ε.1 * r) q.2.1.le
  change q.1 ≤ M at hM
  rw [abs_mul, abs_of_pos ε.2] at hM'
  change M ≤ q.1 + 2 * (ε.1 * |r|) at hM'
  have hMpos := q.2.1.trans_le hM
  have hlog : Real.log q.1 = -ε.1 := by simp [q, qWhittakerQ]
  -- Subtracting the log of the vertex shows the offset is at least one.
  have hR : bcfQScaledOffset ε r = 1 + Real.log (M / q.1) / ε.1 := by
    rw [scaled_offset_eq]
    change 2 + Real.log M / ε.1 = 1 + Real.log (M / q.1) / ε.1
    rw [Real.log_div hMpos.ne' q.2.1.ne', hlog, sub_neg_eq_add, add_div, div_self ε.2.ne']
    ring
  have hratio : 1 ≤ M / q.1 := (le_div_iff₀ q.2.1).2 (by simpa only [one_mul] using hM)
  -- The height is the prescribed maximum times the ratio of the vertex and row radii.
  have hd : bcfQScaledHeight ε r = (κ / 4) * q.1 / M := rfl
  have hκ : 0 < κ := contourSlope_pos
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hratio) ε.2.le)
  · rw [hd]
    positivity
  · rw [hd, div_le_iff₀ hMpos]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  · -- The inequality log x ≤ x - 1 bounds the offset by a linear function of |r|.
    have hratio' : M / q.1 ≤ 1 + 4 * ε.1 * |r| := by
      apply (div_le_iff₀ q.2.1).2
      have h := mul_nonneg (mul_nonneg ε.2.le (abs_nonneg r)) (sub_nonneg.mpr hhalf)
      nlinarith only [h, hM']
    have hlog' := (Real.log_le_sub_one_of_pos (div_pos hMpos q.2.1)).trans
      (sub_le_sub_right hratio' 1)
    have hquot : Real.log (M / q.1) / ε.1 ≤ 4 * |r| := by
      apply (div_le_iff₀ ε.2).2
      linarith only [hlog']
    rw [hR]
    calc
      1 + Real.log (M / q.1) / ε.1 ≤ 4 * (1 + |r|) := by linarith only [hquot]
      _ ≤ C * (1 + |r|) := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · -- Inverting the height gives the row radius divided by the vertex radius.
    have hratio' : M / q.1 ≤ 2 * (1 + |r|) := by
      apply (div_le_iff₀ q.2.1).2
      have h := mul_nonneg (abs_nonneg r) (show 0 ≤ q.1 - ε.1 by linarith)
      nlinarith only [h, hM', q.2.1]
    rw [hd, inv_div]
    calc
      M / (κ / 4 * q.1) = (4 / κ) * (M / q.1) := by field_simp
      _ ≤ (4 / κ) * (2 * (1 + |r|)) := mul_le_mul_of_nonneg_left hratio' (by positivity)
      _ = (8 / κ) * (1 + |r|) := by ring
      _ ≤ C * (1 + |r|) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private theorem strip_sector_gap (ε : PositiveTime) (hε : ε.1 < 1 / 2) (r : ℝ)
    (s : ℂ) (hx : 1 / 2 ≤ s.re) (hy : |s.im| ≤ bcfQScaledHeight ε r) :
    let q := qWhittakerQ ε
    let w := (qLaplaceContour q.1 (ε.1 * r)).1
    let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
    (1 / 2 - (1 + κ) / 4) / 4 * ε.1 ≤ q.1 - sectorCoordinate z := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  let ρ := Real.exp (-ε.1 * s.re)
  let U := Complex.exp (Complex.I * ((-ε.1 * s.im : ℝ) : ℂ))
  let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
  let a : ℝ := (1 + κ) / 4
  let b : ℝ := 1 / 2 - a
  change b / 4 * ε.1 ≤ q.1 - sectorCoordinate z
  have hκ := contourSlope_pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b, a]; linarith only [contourSlope_lt_one]
  have hρ : 0 < ρ := Real.exp_pos _
  have hq : 1 / 2 ≤ q.1 := qWhittakerQ_half_le ε hε
  -- Split the q-power into a real contraction and a rotation.
  have hlog : Real.log q.1 = -ε.1 := by simp [q, qWhittakerQ]
  have hsplit : (Real.log q.1 : ℂ) * s =
      ((-ε.1 * s.re : ℝ) : ℂ) + Complex.I * ((-ε.1 * s.im : ℝ) : ℂ) := by
    rw [hlog]
    apply Complex.ext <;> simp
  have hz : z = (ρ : ℂ) * (U * w) := by
    dsimp only [z, ρ, U]
    rw [hsplit, Complex.exp_add, Complex.ofReal_exp, mul_assoc]
  -- The exponential chord is bounded by the absolute rotation angle.
  have hchord : ‖U - 1‖ ≤ ε.1 * |s.im| := by
    simpa only [U, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ε.2] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -ε.1 * s.im))
  have hdiff : ‖z - (ρ : ℂ) * w‖ ≤ ρ * (ε.1 * bcfQScaledHeight ε r) * ‖w‖ := by
    rw [hz, ← mul_sub, show U * w - w = (U - 1) * w by rw [sub_mul, one_mul],
      norm_mul, norm_mul,
      Complex.norm_of_nonneg hρ.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (hchord.trans (mul_le_mul_of_nonneg_left hy ε.2.le)) (norm_nonneg _)) hρ.le
  have hM : 0 < ‖w‖ := q.2.1.trans_le (contour_norm_bounds _ _ q.2.1.le).1
  -- Apply the sector-coordinate estimate at the unrotated contracted row.
  have hsector : sectorCoordinate z ≤ ρ * q.1 * (1 + a * ε.1) := by
    calc
      sectorCoordinate z ≤ sectorCoordinate ((ρ : ℂ) * w) +
          (1 + κ⁻¹) * ‖z - (ρ : ℂ) * w‖ := sectorCoordinate_le_add_norm _ _
      _ ≤ ρ * q.1 + (1 + κ⁻¹) * (ρ * (ε.1 * bcfQScaledHeight ε r) * ‖w‖) := by
        rw [sectorCoordinate_mul_ofReal _ _ hρ.le, sectorCoordinate_contour]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left hdiff (add_nonneg zero_le_one (inv_nonneg.mpr hκ.le))) _
      _ = ρ * q.1 * (1 + a * ε.1) := by
        change ρ * q.1 + (1 + κ⁻¹) * (ρ * (ε.1 * (κ / 4 * q.1 / ‖w‖)) * ‖w‖) = _
        dsimp [a]
        field_simp [hκ.ne', hM.ne']
        ring
  -- The contraction at Re s = 1/2 beats the rotation error by a fixed margin.
  have hden : 0 < 1 + ε.1 / 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ε.2.le zero_le_two)
  have hnum : 0 ≤ 1 + a * ε.1 :=
    add_nonneg zero_le_one (mul_nonneg ha ε.2.le)
  have hρbound : ρ ≤ (1 + ε.1 / 2)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hden).2
    calc
      ρ * (1 + ε.1 / 2) ≤ Real.exp (-(ε.1 / 2)) * (1 + ε.1 / 2) := by
        apply mul_le_mul_of_nonneg_right _ hden.le
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ε.2.le (sub_nonneg.mpr hx)])
      _ ≤ 1 := exp_neg_mul_one_add_le_one _
  have hmargin : ρ * (1 + a * ε.1) ≤ 1 - b * ε.1 / 2 := by
    calc
      ρ * (1 + a * ε.1) ≤ (1 + ε.1 / 2)⁻¹ * (1 + a * ε.1) :=
        mul_le_mul_of_nonneg_right hρbound hnum
      _ = (1 + a * ε.1) / (1 + ε.1 / 2) := (div_eq_inv_mul _ _).symm
      _ ≤ 1 - b * ε.1 / 2 := by
        apply (div_le_iff₀ hden).2
        have h := mul_nonneg (mul_nonneg hb.le ε.2.le) (show 0 ≤ 1 - ε.1 / 2 by linarith)
        have hab : b * ε.1 = (1 / 2 - a) * ε.1 := rfl
        nlinarith only [h, hab]
  have hsector' : sectorCoordinate z ≤ q.1 * (1 - b * ε.1 / 2) := by
    rw [mul_comm ρ q.1, mul_assoc] at hsector
    exact hsector.trans (mul_le_mul_of_nonneg_left hmargin q.2.1.le)
  have hscale := mul_nonneg (mul_nonneg hb.le ε.2.le) (sub_nonneg.mpr hq)
  nlinarith only [hsector', hscale]

private theorem scaled_vertical_radius (ε : PositiveTime) (r : ℝ) (s : ℂ)
    (hs : s.re = bcfQScaledOffset ε r) :
    let q := qWhittakerQ ε
    let w := (qLaplaceContour q.1 (ε.1 * r)).1
    ‖Complex.exp ((Real.log q.1 : ℂ) * s) * w‖ = q.1 ^ 2 := by
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  change ‖Complex.exp ((Real.log q.1 : ℂ) * s) * w‖ = q.1 ^ 2
  have hM : 0 < ‖w‖ := q.2.1.trans_le (contour_norm_bounds _ _ q.2.1.le).1
  have hlog : Real.log q.1 = -ε.1 := by simp [q, qWhittakerQ]
  -- At the prescribed offset the exponential contracts the radius to q².
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs, scaled_offset_eq, hlog]
  change Real.exp (-ε.1 * (2 + Real.log ‖w‖ / ε.1)) * ‖w‖ = q.1 ^ 2
  rw [show -ε.1 * (2 + Real.log ‖w‖ / ε.1) = (-ε.1 + -ε.1) - Real.log ‖w‖ by
      field_simp [ε.2.ne']
      ring,
    Real.exp_sub, Real.exp_log hM, div_mul_cancel₀ _ hM.ne', Real.exp_add, pow_two]
  rfl

/-- BCF `CwPredef`, `gwwprimeeqn`, and Astra §2A. The strip and the vertical wings
have a common scaled Cauchy gap. The offset and inverse height grow at most linearly
in the row. -/
theorem bcf_q_scaled_geometry :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (ε : PositiveTime), ε.1 < ε₀ → ∀ r r' : ℝ,
        let q := qWhittakerQ ε
        let w := (qLaplaceContour q.1 (ε.1 * r)).1
        let w' := (qLaplaceContour q.1 (ε.1 * r')).1
        let R := bcfQScaledOffset ε r
        let d := bcfQScaledHeight ε r
        let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
        1 ≤ R ∧ 0 < d ∧ d ≤ Real.tan (Real.pi / 8) / 4 ∧
        R ≤ C * (1 + |r|) ∧ d⁻¹ ≤ C * (1 + |r|) ∧
        (∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ d → c * ε.1 ≤ ‖z s - w'‖) ∧
        (∀ s : ℂ, s.re = R → c * ε.1 ≤ ‖z s - w'‖) := by
  let b : ℝ := 1 / 2 - (1 + κ) / 4
  let L : ℝ := 1 + κ⁻¹
  have hb : 0 < b := by dsimp [b]; linarith only [contourSlope_lt_one]
  have hκ := contourSlope_pos
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min (b / 4 / L) (1 / 4), lt_min (by positivity) (by norm_num),
    max 4 (8 / κ), (by norm_num : 0 < (4 : ℝ)).trans_le (le_max_left ..),
    1 / 2, by norm_num, ?_⟩
  intro ε hε r r' q w w' R d z
  obtain ⟨hR, hd, hd₀, hR', hd'⟩ := scaled_geometry_sizes ε hε r
  refine ⟨hR, hd, hd₀, hR', hd', ?_, ?_⟩
  · intro s hx hy
    -- Convert the sector-coordinate margin into the Euclidean Cauchy gap.
    have hsector : b / 4 * ε.1 ≤ q.1 - sectorCoordinate (z s) :=
      strip_sector_gap ε hε r s hx hy
    have hw' : sectorCoordinate w' = q.1 := sectorCoordinate_contour _ _
    have hlip := sectorCoordinate_le_add_norm w' (z s)
    rw [hw', norm_sub_rev] at hlip
    have hgap : b / 4 / L * ε.1 ≤ ‖z s - w'‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      change q.1 ≤ sectorCoordinate (z s) + L * ‖z s - w'‖ at hlip
      linarith only [hsector, hlip]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) ε.2.le).trans hgap
  · intro s hs
    -- On the wings the difference of radii bounds the Euclidean Cauchy gap.
    have hz : ‖z s‖ = q.1 ^ 2 := scaled_vertical_radius ε r s hs
    have hw' : q.1 ≤ ‖w'‖ := (contour_norm_bounds _ _ q.2.1.le).1
    have hq : 1 / 2 ≤ q.1 := qWhittakerQ_half_le ε hε
    have hcontract : q.1 * (1 + ε.1) ≤ 1 := exp_neg_mul_one_add_le_one _
    have hεq := mul_nonneg ε.2.le (sub_nonneg.mpr hq)
    have hdiff : ε.1 / 2 ≤ 1 - q.1 := by nlinarith only [hcontract, hεq]
    calc
      min (b / 4 / L) (1 / 4) * ε.1 ≤ (1 / 4) * ε.1 :=
        mul_le_mul_of_nonneg_right (min_le_right ..) ε.2.le
      _ ≤ q.1 - q.1 ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left hdiff q.2.1.le
        nlinarith only [hh, hεq]
      _ ≤ ‖w'‖ - ‖z s‖ := by rw [hz]; exact sub_le_sub_right hw' _
      _ ≤ ‖z s - w'‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _

end

end KPZErgodicity.GridTail
