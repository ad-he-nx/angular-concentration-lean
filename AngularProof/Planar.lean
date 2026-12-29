module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/- The logarithmic cost of the planar schedule. The large constant in
   the first estimate keeps the proof elementary. -/
namespace Planar
open Finset

noncomputable def g (N j : ℕ) : ℝ :=
  (1 / (1 + (j : ℝ) / 10)^2 + 1 / (N : ℝ)) / (1 + 1 / (N : ℝ))

theorem total (N : ℕ) (hN : 0 < N) : ∑ j ∈ range N, g N j ≤ 201 := by
  let f (k : ℕ) : ℝ := 200 / ((k : ℝ) + 1)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ j ∈ range N, ((f j - f (j+1)) + 1 / (N : ℝ)) := by
      refine sum_le_sum (fun j _ => ?_)
      unfold g
      apply le_trans (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
      apply add_le_add_left
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one]
      have h : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      field_simp
      nlinarith
    _ = f 0 - f N + 1 := by
      rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ ≤ 201 := by
      have h : 0 ≤ f N := by unfold f; positivity
      have z : f 0 = 200 := by simp [f]
      linarith

theorem floor_bound (N j : ℕ) (hN : 0 < N) :
    1 / (2 * (N : ℝ)) ≤ g N j := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold g
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (1 / (2 * (N : ℝ))) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := one_div_le_one_div_of_le zero_lt_one hn
      linarith
    _ = 1 / (N : ℝ) := by field_simp
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The normalized support factor is bounded by 1+j. -/
theorem critical_cost (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ range N, (1 + (j : ℝ)) / g N j ≤ 2 * (N : ℝ)^3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _j ∈ range N, (2 * (N : ℝ)^2) := by
      refine sum_le_sum (fun j hj => ?_)
      have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast (mem_range.mp hj)
      calc
        _ ≤ (N : ℝ) / (1 / (2 * (N : ℝ))) :=
          div_le_div₀ hn.le (by linarith) (by positivity) (floor_bound N j hN)
        _ = _ := by field_simp
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Planar
