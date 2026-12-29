module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Coercivity

/-- X is the radial derivative, y and z are squared norms of the physical
angular gradient and the spherical gradient of h, and w is their dot product.
The inequality uses a Cauchy–Schwarz hypothesis on this last quantity. -/
theorem weightedDrift (r h d X F y z w : ℝ)
    (hr : 0 ≤ r) (hd : 1 ≤ d) (hh : h ≤ 1 / 16) (hy : 0 ≤ y)
    (hz : z ≤ h / 16) (hw : w ^ 2 ≤ y * z) :
    (1 + 7 * r / 16) * X ^ 2 + (1 + 7 * r * h / 8) * y ≤
    (1 + 2 * r * d - r * h) * X ^ 2 + (1 + r * h) * y -
      2 * r * X * w - 2 * r * F * X + r * F ^ 2 := by
  have a := mul_nonneg hr (sq_nonneg (F - X))
  have b := mul_nonneg hr (sq_nonneg (X - 2 * w))
  have c := mul_nonneg hr (sub_nonneg.mpr hw)
  have e := mul_nonneg (mul_nonneg hr (sq_nonneg X)) (sub_nonneg.mpr hd)
  have f := mul_nonneg (mul_nonneg hr (sq_nonneg X)) (sub_nonneg.mpr hh)
  have g := mul_nonneg (mul_nonneg hr hy) (sub_nonneg.mpr hz)
  linarith only [a,b,c,e,f,g]

/-- Absorption of one coordinate of the phase gradient correction. -/
theorem exterior (A L b c : ℝ) (ha : 0 ≤ A) (hl : 2 * A ≤ L) :
    A * (b - c)^2 ≤ L * b^2 + 2 * A * c^2 := by
  linarith only [mul_nonneg ha (sq_nonneg (b + c)),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg b)]

/-- Remainder of the shifted complex flux square, one coordinate at a time. -/
theorem positiveFlux (x y z w : ℝ) :
    z^2 + w^2 ≤ x^2 + y^2 + 2 * (x*z + y*w) + 2 * (z^2 + w^2) := by
  linarith only [sq_nonneg (x + z),sq_nonneg (y + w)]

end Coercivity
