import Erdos749.TrellisProduct
import Erdos749.TrellisTail

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {A B V : Type} {s : Finset V} {D : Finset A} {T : Finset B}
  {F : V → A} {H : V → B} {a : A} {b : B}

lemma tick_total (s : Finset V) (q : V → Prop) [DecidablePred q] :
    ∑ i ∈ s, tick (q i) = #{i ∈ s | q i} := by
  rw [tick_sum]
  congr 2
  ext
  simp

def hits (s : Finset V) (F : V → A) (D : Finset A) : ℝ := ∑ x ∈ s, tick (F x ∈ D)

lemma hits_card (s : Finset V) (F : V → A) (D : Finset A) :
    hits s F D = #{x ∈ s | F x ∈ D} := tick_total s _

lemma hits_fibres [Fintype A] (s : Finset V) (F : V → A) (D : Finset A) :
    hits s F D = ∑ a ∈ D, loadAt s F a := by
  rw [hits, ← sum_fiberwise s F (fun x => tick (F x ∈ D))]
  rw [← sum_filter_of_ne (s := univ) (p := fun a => a ∈ D)]
  · simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro a ha
    trans ∑ _x ∈ s with F _x = a, (1 : ℝ)
    · apply sum_congr rfl
      intro x hx
      exact tick_of ((mem_filter.mp hx).2 ▸ ha)
    · rw [sum_const, nsmul_eq_mul, mul_one]
      rfl
  · intro a _ h
    by_contra ha
    refine h (sum_eq_zero fun x hx => tick_not ?_)
    rw [(mem_filter.mp hx).2]
    exact ha

variable [AddCommGroup B]

def passing (s : Finset V) (F : V → A) (H : V → B) (T : Finset B) (a : A) (b : B) :=
  (cell s F a).filter fun x => H x - b ∈ T

@[simp] lemma mem_passing {x : V} :
    x ∈ passing s F H T a b ↔ (x ∈ s ∧ F x = a) ∧ H x - b ∈ T := by
  simp [passing]

def gain (s : Finset V) (F : V → A) (H : V → B)
    (D : Finset A) (T : Finset B) (a : A) (b : B) : ℝ :=
  if a ∈ D then (passing s F H T a b).card else 0

lemma gain_nonneg : 0 ≤ gain s F H D T a b := by unfold gain; split <;> positivity

lemma gain_le {r : ℝ} (hr : 0 ≤ r) (h : ((passing s F H T a b).card : ℝ) ≤ r) :
    gain s F H D T a b ≤ r := by unfold gain; split <;> assumption

lemma load_gain : gain s F H D T a b ≤ loadAt s F a := by
  apply gain_le (by unfold loadAt; positivity)
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

lemma hits_decompose [Fintype A] (s : Finset V) (F : V → A) (H : V → B)
    (D : Finset A) (T : Finset B) (w : A → B) :
    hits s (fun x => (F x,H x)) (attachRows D T w) = ∑ a, gain s F H D T a (w a) := by
  rw [hits, ← sum_fiberwise s F]
  apply sum_congr rfl
  intro a _
  unfold gain
  by_cases ha : a ∈ D
  · rw [ite_eq_left ha, passing, ← tick_total]
    apply sum_congr rfl
    intro x hx
    simp only [in_rows, (mem_filter.mp hx).2, ha, true_and]
  · rw [ite_eq_right ha]
    apply sum_eq_zero
    intro x hx
    simp [in_rows, (mem_filter.mp hx).2, ha, tick]

end Erdos749.Trellis
