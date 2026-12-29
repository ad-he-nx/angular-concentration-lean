module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

/- The finite orthogonal projection argument in the spectral estimate.
The spectral theorem supplies the projections and the small error vectors. -/
open scoped InnerProductSpace
namespace Angular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι J : Type} [Fintype ι] [Fintype J]

structure Pieces (ι : Type) [Fintype ι] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  P : ι → E →ₗ[ℂ] E
  perp : ∀ i j, i ≠ j → ∀ u v, ⟪P i u, P j v⟫_ℂ = 0
  bessel : ∀ x, ∑ i, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2

lemma orthogonalSum (p : Pieces ι E) (x : ι → E) :
    ‖∑ i, p.P i (x i)‖ ^ 2 = ∑ i, ‖p.P i (x i)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, p.P i (x i))).symm.trans ?_
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single i]
  · exact inner_self_eq_norm_sq_to_K _
  · intro j _ hji
    exact p.perp i j (Ne.symm hji) _ _
  · exact fun h => (h hi).elim

lemma weighted (p : Pieces ι E) (x : E) (c : ι → ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) :
    ‖∑ i, p.P i (c i • x)‖ ≤ b * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg x))).mp
  rw [orthogonalSum p (fun i => c i • x), mul_pow]
  calc
    _ ≤ ∑ i, b ^ 2 * ‖p.P i x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hb).mpr (hc i))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (p.bessel x) (sq_nonneg _)

/-- Finite series and a finite partition, including truncation in the error. -/
theorem finiteEstimate (p : Pieces ι E) (f : E) (v : J → E) (c : ι → J → ℂ)
    (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) (hc : ∀ i j, ‖c i j‖ ≤ b j)
    (e : ι → E) (δ : ℝ) (hδ : 0 ≤ δ)
    (herr : ∑ i, ‖p.P i (e i)‖ ^ 2 ≤ δ ^ 2)
    (hid : ∀ i, p.P i (f + ∑ j, c i j • v j) = p.P i (e i)) :
    ‖∑ i, p.P i f‖ ≤ (∑ j, b j * ‖v j‖) + δ := by
  have he : ‖∑ i, p.P i (e i)‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    rw [orthogonalSum]
    exact herr
  have eq : ∑ i, p.P i f =
      (∑ i, p.P i (e i)) - ∑ j, ∑ i, p.P i (c i j • v j) := by
    rw [Finset.sum_comm (f := fun j i => p.P i (c i j • v j)),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hid, map_add, map_sum, add_sub_cancel_right]
  rw [eq, add_comm]
  apply (norm_sub_le _ _).trans
  apply add_le_add he
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ => weighted p (v j) (fun i => c i j) (b j) (hb j)
    (fun i => hc i j)

theorem projectionBound (f projected : E) (B : ℝ)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (n m : ℕ) (p : Pieces (Fin n) E)
       (v : Fin m → E) (c : Fin n → Fin m → ℂ) (b : Fin m → ℝ) (e : Fin n → E),
       (∑ i, p.P i f) = projected ∧ (∀ j, 0 ≤ b j) ∧ (∀ i j, ‖c i j‖ ≤ b j) ∧
       (∑ j, b j * ‖v j‖) ≤ B ∧ (∑ i, ‖p.P i (e i)‖ ^ 2) ≤ δ ^ 2 ∧
       ∀ i, p.P i (f + ∑ j, c i j • v j) = p.P i (e i)) :
    ‖projected‖ ≤ B := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n,m,p,v,c,b,e,hp,hb,hc,cost,herr,hid⟩ := approx δ hδ
  rw [← hp]
  exact (finiteEstimate p f v c b hb hc e δ hδ.le herr hid).trans
    (add_le_add_left cost δ)

end Angular

namespace Angular
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι J : Type} [Fintype ι]

theorem continuousPiece (p : Pieces ι E) (i : ι) :
    Continuous (p.P i) := by
  have bound : ∀ x, ‖p.P i x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (Finset.single_le_sum (f := fun a => ‖p.P a x‖^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)).trans (p.bessel x)
  exact ((p.P i).mkContinuous 1 bound).continuous

/-- At fixed partition, sum the absolutely bounded series in the Hilbert space.
    The estimate is independent of the number of pieces. -/
theorem sumOfProjectedSeries (p : Pieces ι E)
    (F : ι → E) (v : J → E) (c : ι → J → ℂ) (b : J → ℝ)
    (B : ℝ) (hb : ∀ j, 0 ≤ b j) (hc : ∀ i j, ‖c i j‖ ≤ b j)
    (series : ∀ i, HasSum (fun j => c i j • v j) (F i))
    (majorant : HasSum (fun j => b j * ‖v j‖) B) :
    ‖∑ i, p.P i (F i)‖ ≤ B := by
  classical
  have aux (s : Finset ι) :
      HasSum (fun j => ∑ i ∈ s, p.P i (c i j • v j)) (∑ i ∈ s, p.P i (F i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hi' : HasSum (fun j => p.P i (c i j • v j)) (p.P i (F i)) :=
        (series i).map (p.P i) (continuousPiece p i)
      simp only [Finset.sum_insert hi]
      exact hi'.add ih
  exact (aux Finset.univ).norm_le_of_bounded majorant
    (fun j => weighted p (v j) (fun i => c i j) (b j) (hb j) (fun i => hc i j))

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
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (D^2 / δ^2)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg (sq_nonneg _) (sq_nonneg _)) hn
  obtain ⟨p,F,c,hp,hc,series,error⟩ := mesh n (by exact_mod_cast hn')
  have small : ‖∑ i, p.P i (f + F i)‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hδ.le).mp
    rw [orthogonalSum p (fun i => f + F i)]
    calc
      _ ≤ ∑ _i : Fin n, (D / (n:ℝ))^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (error i) 2)
      _ = D^2 / n := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      _ ≤ δ^2 := by
        have h := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn
        exact (div_le_iff₀ hn').mpr (by linarith)
  have sumid : projected = (∑ i, p.P i (f + F i)) - ∑ i, p.P i (F i) := by
    simp only [map_add, Finset.sum_add_distrib, hp, add_sub_cancel_right]
  rw [sumid]
  have h := sumOfProjectedSeries p F v c b B hb hc series majorant
  exact (norm_sub_le _ _).trans ((add_le_add small h).trans (add_comm δ B).le)

end Angular
