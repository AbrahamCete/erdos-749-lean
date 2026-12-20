import Erdos749.TimberPalette
import Erdos749.TimberRoll

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def rack (i : ℕ) := Classical.choice (swatch (span i) (colors i) (colors_pos i))

def white : Stripe := fun i => (rack i).full
def dyed (n : ℕ) (u : Bool) : Stripe :=
  fun i => (rack i).mark u (book.tag n i)
def fabric (n : ℕ) : Bands (lane n) :=
  fun u => panel (dyed n u) (lane n).a (lane n).b
def count (n : ℕ) := ∏ i ∈ inside n, (rack i).v

lemma below (n : ℕ) (u : Bool) (i : ℕ) : dyed n u i ⊆ white i := (rack i).sub _ _

lemma white_size (ha : Edge a) (hb : Edge b) (hu : a ≤ b) :
    (panel white a b).card ≤ 2^(b-a) := by
  rw [panel_size _ ha hb hu, ← panel_scale ha hb hu]
  exact prod_le_prod fun i _ => (rack i).small

lemma white_partial (ha : Edge a) (hu : a ≤ n) :
    (panel white a n).card ≤ 2^(n-a+pitch n) := by
  have he : a ≤ wall (slot n) := ha.ge.trans (wall_mono.monotone (slot_mono hu))
  have hl := wall_le n
  rw [split _ ha (wall_edge _) he hl, tensor_size (by omega),
    blank _ (slot_wall _),card_univ,word_card]
  refine (Nat.mul_le_mul_right _ (white_size ha (wall_edge _) he)).trans ?_
  rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := border n;omega)

lemma dyed_size (n : ℕ) (u : Bool) (ha : Edge a) (hb : Edge b) (hu : a ≤ b) :
    (panel (dyed n u) a b).card ≤ 2^(b-a) := by
  rw [panel_size _ ha hb hu, ← panel_scale ha hb hu]
  exact prod_le_prod fun i _ => (card_le_card (below n u i)).trans (rack i).small

lemma fabric_size (h : Mature n) (u : Bool) : (fabric n u).card = count n := by
  refine (panel_size (dyed n u) (low_edge n) (high_edge n) (lane n).left).trans ?_
  exact prod_congr rfl fun i hi => (rack i).size _ _ (label_lt h hi)

lemma count_upper (h : Mature n) : count n ≤ 2^(lane n).gap := by
  rw [← fabric_size h true]
  exact dyed_size _ _ (low_edge n) (high_edge n) (lane n).left

lemma count_lower (h : Mature n) : 2^(lane n).gap ≤ purse n * count n := by
  have he : ∏ i ∈ inside n, (16*colors i) ≤ purse n := by
    refine le_trans (b := ∏ _i ∈ inside n, 2^tax n)
      (prod_le_prod fun i hi => color_price (in_wall hi).2) ?_
    rw [prod_const, ← pow_mul,mul_comm (tax n)]
    exact Nat.pow_le_pow_right (by decide) h.inside_budget
  apply le_trans _ (Nat.mul_le_mul_right (count n) he)
  rw [count,← prod_mul_distrib]
  unfold Lane.gap
  rw [← panel_scale (low_edge n) (high_edge n) (lane n).left]
  apply Finset.prod_le_prod
  intro i hi
  exact (rack i).budget (by rw [span_eq];exact h.slab_funds hi)

lemma count_pos (h : Mature n) : 0 < count n := by
  by_contra! hh
  have he := count_lower h
  rw [Nat.eq_zero_of_le_zero hh,mul_zero] at he
  exact (by positivity : 0 < 2^(lane n).gap).not_ge he

end Erdos749.Timber
