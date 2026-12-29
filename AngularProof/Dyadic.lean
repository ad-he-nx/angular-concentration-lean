module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/- The number of stages need not be bounded in advance. The argument
   charges each index to the nearer endpoint of a finite interval. -/
namespace Dyadic
open Finset

def weight (N j : ℕ) : ℝ := (min j (N - j) : ℕ) + (1 : ℝ)

private theorem side (n : ℕ) :
    ∑ j ∈ range n, 1 / ((j : ℝ) + 1)^2 ≤ 2 := by
  let f (k : ℕ) : ℝ := 2 / ((k : ℝ) + 1)
  calc
    _ ≤ ∑ j ∈ range n, (f j - f (j+1)) := by
      refine sum_le_sum (fun j _ => ?_)
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one]
      have h : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      field_simp
      linarith
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ 2 := by
      have h : 0 ≤ f n := by unfold f; positivity
      have z : f 0 = 2 := by simp [f]
      linarith

/-- Summing the inverse squares from the two ends costs at most four. -/
theorem inverse_squares (N : ℕ) :
    ∑ j ∈ range (N+1), 1 / (weight N j)^2 ≤ 4 := by
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^2
  have pos (j : ℕ) : 0 ≤ a j := by unfold a; positivity
  have rev : ∑ j ∈ range (N+1), a (N-j) = ∑ j ∈ range (N+1), a j := by
    simpa using sum_range_reflect a (N+1)
  calc
    _ ≤ ∑ j ∈ range (N+1), (a j + a (N-j)) := by
      refine sum_le_sum (fun j _ => ?_)
      change a (min j (N-j)) ≤ a j + a (N-j)
      rcases le_total j (N-j) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (pos _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (pos _)
    _ = (∑ j ∈ range (N+1), a j) + ∑ j ∈ range (N+1), a j := by
      rw [sum_add_distrib, rev]
    _ ≤ 4 := by
      have h : ∑ j ∈ range (N+1), a j ≤ 2 := side (N+1)
      linarith

/-- For T_j = T₀ b_j^δ and hδ ≥ 2, the hypothesis below follows
from b_j ≥ 1. Only this power comparison is needed for summation. -/
theorem time_budget (N h : ℕ) (T₀ : ℝ) (T : ℕ → ℝ) (h₀ : 0 < T₀)
    (rate : ∀ j ∈ range (N+1), T₀^h * (weight N j)^2 ≤ (T j)^h) :
    ∑ j ∈ range (N+1), 1 / (T j)^h ≤ 4 / T₀^h := by
  calc
    _ ≤ ∑ j ∈ range (N+1), (1 / (weight N j)^2) / T₀^h := by
      refine sum_le_sum (fun j hj => ?_)
      rw [div_div, _root_.mul_comm ((weight N j)^2)]
      apply one_div_le_one_div_of_le _ (rate j hj)
      unfold weight
      positivity
    _ = (∑ j ∈ range (N+1), 1 / (weight N j)^2) / T₀^h := by
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (inverse_squares N) (pow_nonneg h₀.le h)


/-- Length of the first-order schedule in units of c_* R T₀. -/
theorem first_order_length (N : ℕ) :
    ∑ j ∈ range (N+1), (weight N j)^2 / (2:ℝ)^j ≤ 12 := by
  let f (j : ℕ) : ℝ := (2 * (j:ℝ)^2 + 8*j + 12) / 2^j
  calc
    _ ≤ ∑ j ∈ range (N+1), (f j - f (j+1)) := by
      refine sum_le_sum (fun j _ => ?_)
      have hw : weight N j ≤ (j:ℝ) + 1 := by
        unfold weight
        exact add_le_add_left (by exact_mod_cast min_le_left j (N-j)) _
      have hn : 0 ≤ weight N j := by unfold weight; positivity
      have hs := pow_le_pow_left₀ hn hw 2
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one, pow_succ (2:ℝ) j]
      field_simp
      nlinarith
    _ = f 0 - f (N+1) := sum_range_sub' f (N+1)
    _ ≤ 12 := by
      have hn : 0 ≤ f (N+1) := by unfold f; positivity
      have hz : f 0 = 12 := by simp [f]
      linarith

/-- If the width factor is interpolated between adjacent values,
an individual clipping error increases by a factor at most 16. -/
theorem clipped_step (u v : ℝ) (hu : 0 < u) (hv : u ≤ 2 * v) :
    u^2 / v^4 ≤ 16 / u^2 := by
  have hp : 0 < v := by linarith
  have h := pow_le_pow_left₀ hu.le hv 4
  field_simp
  nlinarith
end Dyadic
