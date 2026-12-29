module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.DenseEmbedding

/-!
# From diagonal residuals to a common null carrier

Abstract steps from the proof of Adam Henriksson, *Angular concentration and a
sharp weighted threshold for nonnegative potentials* (Zenodo 25673364).
The spectral theorem, the existence of the partial waves and the potential
construction are outside these statements. The estimates concern fixed input
data. They do not prove the spectral threshold or the absence of eigenvalues.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
namespace Angular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : Type}

/-- Finite family of linear maps with mutually orthogonal ranges and a Bessel bound.
Spectral projections onto disjoint cells are the motivating example. These axioms
also allow zero maps and do not require idempotence or completeness. -/
structure Pieces (ι : Type) [Fintype ι] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  P : ι → E →ₗ[ℂ] E
  perp : ∀ i j, i ≠ j → ∀ u v, ⟪P i u, P j v⟫_ℂ = 0
  bessel : ∀ x, ∑ i, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2

/-- Uniform spectral mesh bound, including infinitely many error coefficients.
    Empty cells may be represented by the zero map. -/
theorem diagonal (f projected : E) (v : J → E) (b : J → ℝ)
    (B D : ℝ) (hb : ∀ j, 0 ≤ b j)
    (majorant : HasSum (fun j => b j * ‖v j‖) B)
    (mesh : ∀ n : ℕ, 0 < n → ∃ (p : Pieces (Fin n) E)
       (F : Fin n → E) (c : Fin n → J → ℂ),
       (∑ i, p.P i f) = projected ∧ (∀ i j, ‖c i j‖ ≤ b j) ∧
       (∀ i, HasSum (fun j => c i j • v j) (F i)) ∧
       ∀ i, ‖p.P i (f + F i)‖ ≤ D / n) :
    ‖projected‖ ≤ B := by
  sorry

end Angular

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
  sorry

end Angular
