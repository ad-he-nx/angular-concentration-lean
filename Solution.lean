module

public import AngularProof.Projection
public import AngularProof.Carrier
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Angular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An absolutely majorized error series of cost B and a family of finite meshes.
On every mesh the piece maps sum to the specified vector when applied to f.
The coefficients may depend on the mesh and the cell, but their common bounds
and the vectors in the series are fixed. A single D controls every mesh. -/
def HasMesh (f projected : E) (B : ℝ) : Prop :=
  ∃ (v : ℕ → E) (b : ℕ → ℝ) (D : ℝ), (∀ j, 0 ≤ b j) ∧
    HasSum (fun j => b j * ‖v j‖) B ∧
    ∀ n : ℕ, 0 < n → ∃ (p : Pieces (Fin n) E)
       (F : Fin n → E) (c : Fin n → ℕ → ℂ),
       (∑ i, p.P i f) = projected ∧ (∀ i j, ‖c i j‖ ≤ b j) ∧
       (∀ i, HasSum (fun j => c i j • v j) (F i)) ∧
       ∀ i, ‖p.P i (f + F i)‖ ≤ D / n

/-- A common null carrier on a countable union of measurable windows.
Here P is only assumed to act by continuous linear maps and to give the indicated
scalar measures by squared norms. The residual estimate need only hold eventually
for each member of a dense family, with a square-summable sequence of costs
depending on that member. No uniformity over the dense family is needed.
The conclusion allows atoms and also covers measures vanishing on all the windows. -/
theorem commonCarrier {X I : Type*} [MeasurableSpace X]
    (vol : Measure X) (μ : E → Measure X) (P : Set X → E →L[ℂ] E)
    (mass : ∀ (u : E) (A : Set X), MeasurableSet A →
        μ u A = ENNReal.ofReal (‖P A u‖ ^ 2))
    (K S : ℕ → Set X) (hK : ∀ i, MeasurableSet (K i)) (hS : ∀ t, MeasurableSet (S t))
    (miss : ∀ i, (∑' t, vol (K i \ S t)) ≠ ∞)
    (f : I → E) (dense : DenseRange f)
    (residual : ∀ j, ∃ B : ℕ → ℝ, Summable (fun t => (B t)^2) ∧
      ∀ᶠ t in atTop, HasMesh (f j) (P (S t) (f j)) (B t)) :
    ∃ N : Set X, MeasurableSet N ∧ vol N = 0 ∧ P ((⋃ i, K i) \ N) = 0 ∧
      ∀ u : E, μ u ((⋃ i, K i) \ N) = 0 ∧
        ∀ ν : Measure X, ν ≪ vol → ν ≤ μ u → ν (⋃ i, K i) = 0 := by
  have hit (j : I) : (∑' t, μ (f j) (S t)) ≠ ∞ := by
    obtain ⟨B, cost, data⟩ := residual j
    have normSum : Summable (fun t => ‖P (S t) (f j)‖ ^ 2) := by
      apply Summable.of_norm_bounded_eventually_nat cost
      filter_upwards [data] with t mesh
      obtain ⟨v, b, D, hb, majorant, cells⟩ := mesh
      have estimate := diagonal (f j) (P (S t) (f j)) v b (B t) D hb majorant cells
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) estimate 2
    simpa only [fun (t : ℕ) => mass (f j) (S t) (hS t)] using normSum.tsum_ofReal_ne_top
  obtain ⟨N, hm, hv, carried⟩ :=
    SpectralCarrier.exhaust vol (fun j => μ (f j)) K S hK hS miss hit
  let A := (⋃ i, K i) \ N
  have hA : MeasurableSet A := (MeasurableSet.iUnion hK).diff hm
  have kills (j : I) : P A (f j) = 0 := by
    have h : μ (f j) A = 0 := carried j
    rw [mass _ _ hA, ENNReal.ofReal_eq_zero] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P A (f j))])
  have zeroP : P A = 0 := by
    have equal : (fun u => P A u) = (fun _ : E => (0 : E)) :=
      dense.equalizer (P A).continuous continuous_const (funext kills)
    exact ContinuousLinearMap.ext (fun u => congrFun equal u)
  refine ⟨N, hm, hv, zeroP, ?_⟩
  intro u
  have hu : μ u A = 0 := by simp [mass u A hA, zeroP]
  exact ⟨hu, fun _ ac part => SpectralCarrier.ac_zero ac part hv hu⟩

end Angular
