module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace CellBand
open Matrix
abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

/-- The parameter s is the scaled mass of one nonnegative bump.
    The hypothesis is the error from the second and higher Volterra terms. -/
theorem firstOrder (s u y : ℝ) (hs : 0 < s) (small : s ≤ 1/32)
    (linear : s/4 ≤ u) (error : |y-u| ≤ Real.exp (2*s) - 1 - 2*s) :
    s/8 ≤ y := by
  have h : ‖(2*s:ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
  have b := Real.norm_exp_sub_one_sub_id_le h
  rw [Real.norm_eq_abs,Real.norm_eq_abs, sq_abs] at b
  have e := (abs_le.mp (error.trans ((le_abs_self _).trans b))).1
  nlinarith [mul_le_mul_of_nonneg_left small hs.le]

/-- An explicit gap is obtained from the two off-diagonal entries alone. -/
theorem gap (S : Plane) (s : ℝ) (hs : 0 < s)
    (det : S.det = 1) (b : s/8 ≤ S 0 1) (c : s/8 ≤ S 1 0) :
    4 + s^2 / 16 ≤ S.trace^2 ∧ 2 < |S.trace| := by
  rw [Matrix.det_fin_two] at det
  have e := mul_le_mul b c (by linarith) (by linarith)
  have f : 4 + s^2 / 16 ≤ S.trace^2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_nonneg (S 0 0 - S 1 1)]
  refine ⟨f, ?_⟩
  apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  nlinarith [sq_pos_of_pos hs]

theorem relation (S : Plane) (det : S.det = 1) :
    S * S = S.trace • S - 1 := by
  rw [Matrix.det_fin_two] at det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    nlinarith

/-- An algebraic substitute for choosing eigenvectors uniformly on a band. -/
theorem powers (S : Plane) (det : S.det = 1) (n : ℕ) :
    ∃ a b : ℝ, S^n = a • (1 : Plane) + b • S ∧ a^2 + S.trace*a*b + b^2 = 1 := by
  induction n with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h,e⟩ := ih
    refine ⟨-b,a+S.trace*b,?_,?_⟩
    · rw [pow_succ,h,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,relation S det,
        smul_sub,smul_smul,add_smul,neg_smul,mul_comm b S.trace]
      abel
    · convert e using 1
      ring

theorem elliptic (S : Plane) (det : S.det = 1) (n : ℕ) (g : ℝ)
    (separation : g ≤ 4-S.trace^2) :
    ∃ a b : ℝ, S^n = a • (1 : Plane) + b • S ∧ g*a^2 ≤ 4 ∧ g*b^2 ≤ 4 := by
  obtain ⟨a,b,h,e⟩ := powers S det n
  refine ⟨a,b,h,?_,?_⟩
  · have aux : (4-S.trace^2)*a^2 + (2*b+S.trace*a)^2 = 4 := by
      rw [show (4-S.trace^2)*a^2 + (2*b+S.trace*a)^2 =
        4*(a^2+S.trace*a*b+b^2) by ring,e,mul_one]
    linarith [sq_nonneg (2*b+S.trace*a),mul_le_mul_of_nonneg_right separation (sq_nonneg a)]
  · have aux : (4-S.trace^2)*b^2 + (2*a+S.trace*b)^2 = 4 := by
      rw [show (4-S.trace^2)*b^2 + (2*a+S.trace*b)^2 =
        4*(a^2+S.trace*a*b+b^2) by ring,e,mul_one]
    linarith [sq_nonneg (2*a+S.trace*b),mul_le_mul_of_nonneg_right separation (sq_nonneg b)]

/-- Both signs of the trace are allowed. The one-step comparison
    avoids choosing an expanding eigenvector as the parameters vary. -/
theorem hyperbolic (S : Plane) (det : S.det = 1) (δ : ℝ)
    (pos : 0 ≤ δ) (sep : 2+δ ≤ |S.trace|) (n : ℕ) :
    2*(1+δ/2)^n ≤ |(S^n).trace| := by
  let T (k : ℕ) := (S^k).trace
  have recur (k : ℕ) : T (k+2) = S.trace*T (k+1) - T k := by
    unfold T
    rw [pow_add, sq, relation S det, mul_sub, mul_smul_comm, mul_one, ← pow_succ,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have step (k : ℕ) : (1+δ/2)*|T k| ≤ |T (k+1)| := by
    induction k with
    | zero =>
      have tzero : T 0=2 := by simp [T,Matrix.trace_fin_two]; norm_num
      have tone : T 1=S.trace := by simp [T]
      rw [tzero,tone,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    | succ k ih =>
      have tri := abs_sub_abs_le_abs_sub (S.trace*T (k+1)) (T k)
      rw [abs_mul, ← recur k] at tri
      have h := mul_le_mul_of_nonneg_right sep (abs_nonneg (T (k+1)))
      nlinarith [abs_nonneg (T k),abs_nonneg (T (k+1))]
  change 2*(1+δ/2)^n ≤ |T n|
  induction n with
  | zero =>
    have e : T 0=2 := by simp [T,Matrix.trace_fin_two]; norm_num
    rw [e]
    norm_num
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, mul_comm 2, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (step k)

end CellBand
