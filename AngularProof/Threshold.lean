module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

/- In the measure dr/r, put x = log(r |V|), y = log r.
   At V = 0 both densities vanish. The variables below describe V ≠ 0 on r ≥ 1.
   This checks pointwise comparison only, not a spectral converse. -/
namespace Threshold

open Real

theorem exact_range (p σ : ℝ) :
    (∀ x y : ℝ, 0 ≤ y →
      min (exp x) (exp (2 * x)) ≤ exp (p*x + (σ-p+1)*y)) ↔
    1 ≤ p ∧ p ≤ 2 ∧ p-1 ≤ σ := by
  constructor
  · intro h
    have pos := h 1 0 le_rfl
    have neg := h (-1) 0 le_rfl
    have rad := h 0 1 zero_le_one
    rw [min_eq_left (exp_le_exp.mpr (by linarith)), exp_le_exp] at pos
    rw [min_eq_right (exp_le_exp.mpr (by linarith)), exp_le_exp] at neg
    rw [mul_zero, min_self, exp_le_exp] at rad
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hp,hq,hw⟩ x y hy
    have weight : 0 ≤ (σ-p+1)*y := mul_nonneg (by linarith) hy
    rcases le_total 0 x with hx | hx
    · apply min_le_of_left_le
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hp hx]
    · apply min_le_of_right_le
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonpos_right hq hx]

end Threshold
