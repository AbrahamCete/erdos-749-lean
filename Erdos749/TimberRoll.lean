import Erdos749.TimberPanel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma wall_size (S : Stripe) (h : i ≤ j) :
    (panel S (wall i) (wall j)).card = ∏ k ∈ Ico i j, (S k).card := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [blank _ rfl,card_univ, word_card,Nat.sub_self,pow_zero]
    simp
  | succ j h ih =>
    have hl := wall_mono.monotone h
    have hu := wall_mono.monotone (Nat.le_succ j)
    rw [split S (wall_edge i) (wall_edge j) hl hu,
      tensor_size (by omega), ih, one_wall S j, prod_Ico_succ_top h]
    rfl

lemma wall_cap (S T : Stripe) (g : ℕ → ℕ) (h : i ≤ j)
    (hu : ∀ k ∈ Ico i j, Bound (S k) (T k) (g k)) :
    Bound (panel S (wall i) (wall j)) (panel T (wall i) (wall j))
      (∏ k ∈ Ico i j, g k) := by
  induction j, h using Nat.le_induction with
  | base =>
    intro z
    apply (card_le_univ _).trans
    rw [word_card,Nat.sub_self]
    simp
  | succ j h ih =>
    have hl := wall_mono.monotone h
    have hr := wall_mono.monotone (Nat.le_succ j)
    rw [split S (wall_edge i) (wall_edge j) hl hr,
      split T (wall_edge i) (wall_edge j) hl hr,one_wall S j,one_wall T j,
      prod_Ico_succ_top h]
    apply tensor_bound (by omega)
    · apply ih
      intro k hk
      exact hu k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.trans (Nat.lt_succ_self _)⟩)
    exact hu j (mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩)

lemma wall_digits (h : i ≤ j) :
    ∑ k ∈ Ico i j, span k = wall j - wall i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [sum_Ico_succ_top h,ih,span]
    have := wall_mono.monotone h
    have : wall j ≤ wall (j+1) := wall_mono.monotone (Nat.le_succ j)
    omega

lemma panel_size (S : Stripe) (ha : Edge a) (hb : Edge b) (hu : a ≤ b) :
    (panel S a b).card = ∏ i ∈ poles a b, (S i).card := by
  have hh := wall_size S (slot_mono hu)
  rwa [show wall (slot a)=a from ha,show wall (slot b)=b from hb] at hh

lemma panel_cap (S T : Stripe) (g : ℕ → ℕ) (ha : Edge a) (hb : Edge b) (hu : a ≤ b)
    (hf : ∀ k ∈ poles a b, Bound (S k) (T k) (g k)) :
    Bound (panel S a b) (panel T a b) (∏ k ∈ poles a b, g k) := by
  have hh := wall_cap S T g (slot_mono hu) hf
  rwa [show wall (slot a)=a from ha,show wall (slot b)=b from hb] at hh

lemma panel_scale (ha : Edge a) (hb : Edge b) (hu : a ≤ b) :
    ∏ k ∈ poles a b, 2^span k = 2^(b-a) := by
  have hh := wall_digits (slot_mono hu)
  rw [show wall (slot a)=a from ha,show wall (slot b)=b from hb] at hh
  rw [prod_pow_eq_pow_sum, poles,hh]

end Erdos749.Timber
