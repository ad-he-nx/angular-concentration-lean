module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public noncomputable section

/- A cell consists of a family of transfer matrices indexed by a parameter.
   The group can be the real special linear group with its operator norm.
   The hypotheses describe spectra after the band edges have been removed. -/
namespace Reflectors
variable {X G : Type} [Group G]

structure Bound (G : Type) [Group G] where
  size : G → ℝ
  nonneg : ∀ a, 0 ≤ size a
  submul : ∀ a b, size (a * b) ≤ size a * size b

variable {b : Bound G}

structure Cell (X : Type) {G : Type} [Group G] (b : Bound G) where
  matrix : X → G
  expands : X → Prop
  powers : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x, b.size ((matrix x ^ n)⁻¹) ≤ B
  high : ∀ A : ℝ, ∃ n : ℕ, 0 < n ∧ ∀ x, expands x → A < b.size (matrix x ^ n)
  low : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) x, ¬ expands x → b.size ((matrix x ^ n)⁻¹) ≤ C

inductive Product : List (Cell X b) → (X → G) → Prop
  | nil : Product [] (fun _ => 1)
  | cons {S : List (Cell X b)} {P : X → G} (c : Cell X b) (n : ℕ)
      (hn : 0 < n) (hp : Product S P) :
      Product (c :: S) (fun x => c.matrix x ^ n * P x)

theorem build (S : List (Cell X b)) (A : ℝ) (ha : 0 < A) :
    ∃ (P : X → G) (B : ℝ), Product S P ∧ 0 < B ∧
      (∀ x, b.size ((P x)⁻¹) ≤ B) ∧
      (∀ x, (∃ c ∈ S, c.expands x) → A < b.size (P x)) := by
  induction S generalizing A with
  | nil =>
    refine ⟨fun _ => 1, b.size 1 + 1, .nil,
      add_pos_of_nonneg_of_pos (b.nonneg _) one_pos, ?_, ?_⟩
    · intro x
      simp
    · simp
  | cons c S ih =>
    obtain ⟨C, hc, hlow⟩ := c.low
    obtain ⟨P, B, hp, hb, hB, hP⟩ := ih (C*A) (mul_pos hc ha)
    obtain ⟨n, hn, hh⟩ := c.high (A*B)
    obtain ⟨D, hd, hD⟩ := c.powers n
    refine ⟨fun x => c.matrix x ^ n * P x, B*D, .cons c n hn hp, mul_pos hb hd, ?_, ?_⟩
    · intro x
      rw [mul_inv_rev]
      exact (b.submul _ _).trans (mul_le_mul (hB x) (hD x) (b.nonneg _) hb.le)
    · intro x hx
      by_contra! h
      by_cases good : c.expands x
      · apply not_le.mpr (hh x good)
        calc
          _ = b.size ((c.matrix x ^ n * P x) * (P x)⁻¹) := by simp
          _ ≤ _ := b.submul _ _
          _ ≤ A*B := mul_le_mul h (hB x) (b.nonneg _) ha.le
      · have rest : ∃ d ∈ S, d.expands x := by
          obtain ⟨d,hd',hdx⟩ := hx
          rcases List.mem_cons.mp hd' with eq | mem
          · subst d
            exact (good hdx).elim
          · exact ⟨d,mem,hdx⟩
        apply not_le.mpr (hP x rest)
        calc
          _ = b.size ((c.matrix x ^ n)⁻¹ * (c.matrix x ^ n * P x)) := by simp
          _ ≤ _ := b.submul _ _
          _ ≤ C*A := mul_le_mul (hlow n x good) h (b.nonneg _) hc.le

theorem simultaneous (S : List (Cell X b)) (cover : ∀ x, ∃ c ∈ S, c.expands x)
    (A : ℝ) (ha : 0 < A) : ∃ P, Product S P ∧ ∀ x, A < b.size (P x) := by
  obtain ⟨P, _, hp, _, _, h⟩ := build S A ha
  exact ⟨P,hp,fun x => h x (cover x)⟩

end Reflectors
