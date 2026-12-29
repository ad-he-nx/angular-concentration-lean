module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

open Filter Metric Topology
namespace Winding
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- In the phase argument X is L¹ on the energy interval. L n integrates
    against a scalar mode of modulus one. Pointwise decay on a compact
    family of coefficient functions gives a single lower frequency cutoff. -/
theorem uniform (K : Set X) (compact : IsCompact K)
    (L : ℕ → X → Y) (target : Y)
    (contract : ∀ n x y, dist (L n x) (L n y) ≤ dist x y)
    (decay : ∀ x ∈ K, Tendsto (fun n => L n x) atTop (𝓝 target))
    (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (L n x) target < ε := by
  obtain ⟨t, inside, finite, cover⟩ :=
    compact.finite_cover_balls (half_pos positive)
  have net : ∀ᶠ n in atTop, ∀ y ∈ t, dist (L n y) target < ε/2 :=
    (eventually_all_finite finite).mpr (fun y hy =>
      (Metric.tendsto_nhds.mp (decay y (inside hy))) _ (half_pos positive))
  filter_upwards [net] with n hn
  intro x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover hx)
  obtain ⟨yt,xy⟩ := Set.mem_iUnion.mp hy
  have cmp := (contract n x y).trans_lt (mem_ball.mp xy)
  exact (dist_triangle (L n x) (L n y) target).trans_lt
    (by linarith [hn y yt])

end Winding
