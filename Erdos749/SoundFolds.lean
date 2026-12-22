import Erdos749.SoundLayers
import Erdos749.SoundFilm

/-! A sum in a folded digit has a matching of at least half the
positions, counting diagonal trials just once. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}

variable {x y t : ℕ} {S : WordSet I} {L : Finset I}

lemma turn_iff (hx : x < m) (hy : y < m) (t : ℕ) :
    turn m t x = y ↔ x + y ≡ t [MOD m] := by
  constructor
  · intro he
    rw [add_comm,← he]
    exact turn_eq hx t
  · intro he
    apply Nat.ModEq.eq_of_lt_of_lt _ (turn_lt (by omega) _ _) hy
    exact Nat.ModEq.add_right_cancel' x ((turn_eq hx t).trans (by rw [add_comm] at he; exact he.symm))

lemma turn_twice (hx : x < m) (t : ℕ) : turn m t (turn m t x) = x :=
  (turn_iff (turn_lt (by omega) _ _) hx t).mpr (turn_eq hx t)

def trials (m t : ℕ) := (range m).filter fun b => b ≤ turn m t b
def pair (v m t : ℕ) (i j : I) (b : ℕ) : WordSet I :=
  {(v,i,b),(v,j,turn m t b)}

lemma many (m t : ℕ) : m ≤ 2 * #(trials m t) := by
  have he : range m ⊆ trials m t ∪ (trials m t).image (turn m t) := by
    intro x hx
    by_cases h : x ≤ turn m t x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    have hh := turn_twice (mem_range.mp hx) t
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_range.mpr (turn_lt (Nat.zero_lt_of_lt (mem_range.mp hx)) t x),by omega⟩,hh⟩)
  conv_lhs => rw [← card_range m]
  rw [two_mul]
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma trials_pair (v m t : ℕ) (i j : I) :
    (↑(trials m t) : Set ℕ).PairwiseDisjoint (pair v m t i j) := by
  intro x hx y hy hn
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  obtain ⟨hn',hy⟩ := mem_filter.mp hy
  have h₁ := turn_twice (mem_range.mp hm) t
  have h₂ := turn_twice (mem_range.mp hn') t
  apply disjoint_left.mpr
  rintro ⟨w,k,b⟩ hu hv
  simp only [pair,mem_insert,mem_singleton,Prod.mk.injEq] at hu hv
  grind

lemma trials_inside (hv : v ≤ h) (hm : m ≤ 2^v) (hi : i ∈ L) (hj : j ∈ L) (a t : ℕ) :
    ∀ x ∈ trials m t, pair v m t i j x ⊆ (toss L a h).pool := by
  intro x hx
  have hx' := mem_range.mp (mem_filter.mp hx).1
  apply insert_subset
  · exact mem_stockade.mpr ⟨hv,hi,hx'.trans_le hm⟩
  · exact singleton_subset_iff.mpr (mem_stockade.mpr
      ⟨hv,hj,(turn_lt (Nat.zero_lt_of_lt hx') _ _).trans_le hm⟩)

def Hit (S : WordSet I) (v m : ℕ) (i j : I) (t : ℕ) : Prop :=
  ∃ x ∈ slice S v m i, ∃ y ∈ slice S v m j, x+y ≡ t [MOD m]

lemma trial_hit (hx : x ∈ trials m t) (hs : pair v m t i j x ⊆ S) :
    Hit S v m i j t := by
  have hm := mem_range.mp (mem_filter.mp hx).1
  exact ⟨x,mem_slice.mpr ⟨hm,hs (mem_insert_self ..)⟩,turn m t x,
    mem_slice.mpr ⟨turn_lt (Nat.zero_lt_of_lt hm) _ _,hs (mem_insert_of_mem (mem_singleton_self _))⟩,
    by rw [add_comm]; exact turn_eq hm _⟩

lemma pair_pay (L : Finset I) (a h v m t : ℕ) (i j : I) (x : ℕ) :
    (freq a v)^2 ≤ (toss L a h).chance (pair v m t i j x) := by
  let X := (v,i,x)
  let Y := (v,j,turn m t x)
  change _ ≤ ∏ z ∈ ({X,Y} : WordSet I), freq a z.1
  by_cases he : X = Y
  · rw [he,pair_eq_singleton,prod_singleton,pow_two]
    have hn : 0 ≤ freq a v := (toss L a h).pos X
    exact mul_le_of_le_one_left hn (min_le_left ..)
  · rw [prod_insert (by simpa using he),prod_singleton]
    exact (sq _).le

end Erdos749.Sound
