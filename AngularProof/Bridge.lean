module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace Reflector
/-- S = [[a,b],[c,d]]. For any expanding unit input (x,y), the
    perpendicular to Sᵀ S (x,y) is a contracting input. The polynomial
    form below does not depend on a choice of singular vectors. -/
theorem contraction (a b c d x y A : ℝ)
    (det : a*d-b*c=1) (unit : x^2+y^2=1)
    (pos : 0 < A) (expansion : A^2 < (a*x+b*y)^2+(c*x+d*y)^2) :
    ∃ u v : ℝ, u^2+v^2 = 1 ∧ A^2*((a*u+b*v)^2+(c*u+d*v)^2)<1 := by
  let s := a*x+b*y
  let t := c*x+d*y
  let p := -(b*s+d*t)
  let q := a*s+c*t
  have eq1 : a*p+b*q = -t := by
    calc
      _ = -(a*d-b*c)*t := by unfold p q; ring
      _ = _ := by rw [det]; ring
  have eq2 : c*p+d*q = s := by
    calc
      _ = (a*d-b*c)*s := by unfold p q; ring
      _ = _ := by rw [det, one_mul]
  have dot : x*q-y*p=s^2+t^2 := by unfold p q s t; ring
  have ge : (s^2+t^2)^2 ≤ p^2+q^2 := by
    calc
      _ = (x*q-y*p)^2 := by rw [dot]
      _ ≤ (x*q-y*p)^2 + (x*p+y*q)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (x^2+y^2)*(p^2+q^2) := by ring
      _ = _ := by rw [unit,one_mul]
  have hp : 0 < s^2+t^2 := lt_trans (sq_pos_of_pos pos) expansion
  have h : A^2*(s^2+t^2)<p^2+q^2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right expansion hp) (by rwa [← sq])
  let r := Real.sqrt (p^2+q^2)
  have hr : r^2=p^2+q^2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < r := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hp) ge)
  refine ⟨p/r,q/r,?_,?_⟩
  · rw [div_pow, div_pow, ← add_div, hr, div_self (by rw [← hr]; positivity)]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq1,
        ← mul_div_assoc, ← mul_div_assoc, ← add_div, eq2,
        div_pow, div_pow, ← add_div, ← mul_div_assoc, neg_sq]
    apply (div_lt_iff₀ (by positivity : 0 < r^2)).mpr
    rw [hr, one_mul, add_comm (t^2)]
    exact h
end Reflector
