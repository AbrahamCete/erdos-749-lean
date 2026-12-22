import Erdos749.InletRun

/-! No future row can change the old representations below the
advertised delay. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ}
def stream (Z : ℕ → Finset ℕ) : Set ℕ := {x | ∃ i, x ∈ Z i}

namespace Run
variable (h : Run S Z)

include h
lemma ordered : StrictMono S :=
  strictMono_nat_of_lt_succ fun i => by rw [h.next i]; exact advance _

lemma grows : Monotone Z :=
  monotone_nat_of_le_succ fun i => (h.rises i).keeps

lemma old_only (i n : ℕ) (hx : x < 2^(S i-9)) (hn : x ∈ Z n) : x ∈ Z i := by
  induction n with
  | zero => exact h.grows (Nat.zero_le i) hn
  | succ n ih =>
    rcases le_or_gt (n+1) i with hi|hi
    · exact h.grows hi hn
    · apply ih
      by_contra he
      have h' := (h.rises n).delay x hn he
      have := h.ordered.monotone (show i ≤ n by omega)
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide)
        (show S i-9 ≤ S n-9 by omega)).trans h')) hx

lemma settled (i : ℕ) (hx : x < 2^(S i-9)) :
    x ∈ stream Z ↔ x ∈ Z i :=
  ⟨fun ⟨_,hn⟩ => h.old_only _ _ hx hn,fun hh => ⟨_,hh⟩⟩

lemma rep (i : ℕ) (ht : t < 2^(S i-9)) : sumRep (stream Z) t ≤ sumRep (↑(Z i)) t :=
  prefix_le fun _ hx => (h.settled i (hx.trans_lt ht)).mp

lemma leads (t : ℕ) : ∃ i, t < 2^(S (i+1)-9) := by
  refine ⟨t+9,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
  have : t+9+1 ≤ S (t+9+1) := h.ordered.id_le (t+9+1)
  omega

lemma located (ht : 2^(S 0-9) ≤ t) :
    ∃ i, 2^(S i-9) ≤ t ∧ t < 2^(S (i+1)-9) := by
  let i := Nat.find (h.leads t)
  refine ⟨i,?_,Nat.find_spec (h.leads t)⟩
  rcases hi : i with _|j
  · exact ht
  · exact not_lt.mp (Nat.find_min (h.leads t) (show j < i by omega))

lemma near (i : ℕ) : lit (stream Z) (S i) (epoch (S i)) := by
  intro u hu
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) ((h.rises i).bright u hu)
  intro x hx
  obtain ⟨hl,hh,hn⟩ := missed.mp hx
  refine missed.mpr ⟨hl,hh,fun h' => hn ?_⟩
  obtain ⟨y,hy,z,hz,he⟩ := Set.mem_add.mp h'
  exact Set.mem_add.mpr ⟨_,⟨_,hy⟩,_,⟨_,hz⟩,he⟩

end Run

end Erdos749.Inlet
