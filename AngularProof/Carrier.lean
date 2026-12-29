module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace SpectralCarrier
variable {X J : Type*} [MeasurableSpace X]

/-- A fixed energy interval, one coupling, and arbitrarily many test vectors.
    The same exceptional set serves all the scalar spectral measures. -/
theorem carrier (vol : Measure X) (μ : J → Measure X) (K : Set X)
    (S : ℕ → Set X) (hK : MeasurableSet K) (hS : ∀ n, MeasurableSet (S n))
    (miss : (∑' n, vol (K \ S n)) ≠ ∞)
    (hit : ∀ j, (∑' n, μ j (S n)) ≠ ∞) :
    ∃ N : Set X, MeasurableSet N ∧ vol N = 0 ∧ ∀ j, μ j (K \ N) = 0 := by
  let N := limsup (fun n => K \ S n) atTop
  refine ⟨N, MeasurableSet.measurableSet_limsup (fun n => hK.diff (hS n)),
    measure_limsup_atTop_eq_zero miss, ?_⟩
  intro j
  apply measure_mono_null _ (measure_limsup_atTop_eq_zero (hit j))
  intro x hx
  have hn : x ∉ limsup (fun n => K \ S n) atTop := hx.2
  rw [mem_limsup_iff_frequently_mem] at hn ⊢
  apply Eventually.frequently
  refine (not_frequently.mp hn).mono ?_
  intro n hn'
  by_contra hn''
  exact hn' ⟨hx.1,hn''⟩

/-- Countably many compact windows give a common null carrier on their union. -/
theorem exhaust (vol : Measure X) (μ : J → Measure X) (K S : ℕ → Set X)
    (hK : ∀ i, MeasurableSet (K i)) (hS : ∀ n, MeasurableSet (S n))
    (miss : ∀ i, (∑' n, vol (K i \ S n)) ≠ ∞)
    (hit : ∀ j, (∑' n, μ j (S n)) ≠ ∞) :
    ∃ N : Set X, MeasurableSet N ∧ vol N = 0 ∧ ∀ j, μ j ((⋃ i, K i) \ N) = 0 := by
  choose N hm hv hμ using fun i => carrier vol μ (K i) S (hK i) hS (miss i) hit
  refine ⟨⋃ i, N i, MeasurableSet.iUnion hm, measure_iUnion_null hv, ?_⟩
  intro j
  apply measure_mono_null _ (measure_iUnion_null (fun i => hμ i j))
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
  exact Set.mem_iUnion.mpr ⟨i,hi,fun h => hx.2 (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

theorem ac_zero {vol μ ν : Measure X} {K N : Set X}
    (ac : ν ≪ vol) (part : ν ≤ μ) (null : vol N = 0) (carrier : μ (K \ N) = 0) :
    ν K = 0 := by
  have h : ν (K \ N) = 0 := le_antisymm ((part _).trans_eq carrier) zero_le
  apply measure_mono_null (t := N ∪ (K \ N))
  · exact fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  exact measure_union_null (ac null) h

end SpectralCarrier
