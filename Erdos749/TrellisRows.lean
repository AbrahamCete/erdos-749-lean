import Erdos749.TrellisLoad

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {A B V : Type} {s : Finset V} {D : Finset A} {T : Finset B}
  {F : V → A} {H : V → B} {a : A} {b : B}

variable [AddCommGroup B] [Fintype B]

lemma single_avg (T : Finset B) (x : B) :
    (𝔼 b, tick (x - b ∈ T)) = T.card / (Fintype.card B : ℝ) := by
  trans 𝔼 b, tick (b ∈ T)
  · exact Fintype.expect_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  · rw [expect_eq_sum_div_card, tick_total, card_univ]
    simp

lemma passing_avg (s : Finset V) (F : V → A) (H : V → B) (T : Finset B) (a : A) :
    (𝔼 b, ((passing s F H T a b).card : ℝ)) =
    loadAt s F a * (T.card / (Fintype.card B : ℝ)) := by
  simp only [passing, ← tick_total, avg_sum, single_avg, sum_const, nsmul_eq_mul]
  rfl

variable [Fintype A]

lemma gain_total (s : Finset V) (F : V → A) (H : V → B) (D : Finset A) (T : Finset B) :
    ∑ a, 𝔼 b, gain s F H D T a b =
    hits s F D * (T.card / (Fintype.card B : ℝ)) := by
  rw [hits_fibres, sum_mul, ← sum_filter_of_ne (s := univ) (p := fun a => a ∈ D)]
  · simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro a ha
    simpa only [gain, ite_eq_left ha] using passing_avg s F H T a
  · intro a _ h
    by_contra ha
    simp [gain, ha] at h

theorem rows_light {r : ℝ} (hr : 0 < r)
    (h : ∀ a b, gain s F H D T a b ≤ r) :
    Light (fun w : A → B => hits s (fun x => (F x,H x)) (attachRows D T w)) r
      (hits s F D * (T.card / (Fintype.card B : ℝ))) := by
  rw [← gain_total s F H D T]
  simp only [hits_decompose]
  apply independent
  exact fun a => bounded_light hr fun b => ⟨gain_nonneg, h a b⟩

end Erdos749.Trellis
