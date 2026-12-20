import Erdos749.TimberWeight

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma individual {S : Finset ℕ} {g : ℕ → Label} {x : Label} (hr : 0 < r)
    (h : harm S g n x ≤ 1/(2*(r:ℝ)^2)) (hl : l < n) :
    ((choices S x (g l):ℝ)^8-1)*(2*(r:ℝ)^2) ≤ ((n-l:ℕ):ℝ)^2 := by
  have hh : extra S x (g l)/(((n-l:ℕ):ℝ)^2) ≤ 1/(2*(r:ℝ)^2) :=
    (single_le_sum (f := fun i => extra S x (g i)/(((n-i:ℕ):ℝ)^2))
      (fun i _ => div_nonneg (extra_nonneg ..) (sq_nonneg _)) (mem_range.mpr hl)).trans h
  have hp := Nat.sub_pos_of_lt hl
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hh
  exact hh

lemma separate (hr : 0 < r) (hd : 0 < d) (hk : 1 ≤ k)
    (h : ((k:ℝ)^8-1)*(2*(r:ℝ)^2) ≤ (d:ℝ)^2) :
    (d ≤ r → k = 1) ∧ k^4 ≤ d := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hw : (k:ℝ)^8 ≤ d^2 ∨ k = 1 := by
    rcases hk.eq_or_lt with h'|h'
    · exact Or.inr h'.symm
    have hu : (2:ℝ) ≤ (k:ℝ)^8 := by
      exact_mod_cast (show 2 ≤ k^8 from (show 2 ≤ k from h').trans
        (Nat.le_self_pow (by decide) _))
    left
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) ht)
      (by linarith : 0 ≤ (k:ℝ)^8-1)]
  constructor
  · intro hu
    by_contra hn
    have hb : (2:ℝ) ≤ (k:ℝ)^8 := by
      exact_mod_cast (show 2 ≤ k^8 from (by omega : 2 ≤ k).trans
        (Nat.le_self_pow (by decide) _))
    have hh : (d:ℝ)^2 ≤ r^2 := by exact_mod_cast Nat.pow_le_pow_left hu 2
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (r:ℝ))]
  rcases hw with he|rfl
  · rw [show 8 = 4*2 by decide,pow_mul] at he
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by exact_mod_cast he)
  simpa

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma Mature.ink_budget (h : Mature n) :
    (inside n).card*2048*radius n^2 ≤ ink n := by
  rw [ink,radius,← pow_mul,show 10 = 2+4*2 by decide,pow_add]
  apply Nat.mul_le_mul_right
  have hh := h.inside_size
  unfold bits at hh
  have ht : (inside n).card*2048 ≤ 2*epoch n := by omega
  exact ht.trans (by nlinarith)


structure Palette where
  tag : ℕ → Label
  available : ∀ n i, tag n i < ink n
  next : ∀ n, Mature n → ∀ l < n, n-l ≤ radius n →
    choices (inside n) (tag n) (tag l) = 1
  span : ∀ n, Mature n → ∀ l < n, choices (inside n) (tag n) (tag l) ^ 4 ≤ n-l

theorem palette : Nonempty Palette := by
  let R (n : ℕ) (g : ℕ → Label) (x : Label) :=
    (∀ i, x i < ink n) ∧ (Mature n → harm (inside n) g n x ≤ 1/(2*(radius n:ℝ)^2))
  have he : ∃ g, ∀ n, R n g (g n) := by
    refine serial (α := fun _ => Label) R ?_ ?_
    · intro n f g h x hx
      refine ⟨hx.1,fun hn => ?_⟩
      apply le_trans _ (hx.2 hn)
      unfold harm
      exact le_of_eq (sum_congr rfl fun i hi => by rw [h _ (mem_range.mp hi)])
    intro n g _
    by_cases hn : Mature n
    · obtain ⟨x,hx,he⟩ := weighted_choice (inside n) (ink_pos n) (radius_pos n)
        hn.ink_budget g n
      exact ⟨x,hx,fun _ => he⟩
    exact ⟨fun _ => 0,fun _ => ink_pos n,fun h => (hn h).elim⟩
  obtain ⟨g,hg⟩ := he
  have hh (n : ℕ) (hn : Mature n) (l : ℕ) (hl : l < n) :=
    separate (radius_pos n) (Nat.sub_pos_of_lt hl)
      (choices_bounds (inside n) (g n) (g l)).1
      (individual (radius_pos n) ((hg n).2 hn) hl)
  exact ⟨g,fun n => (hg n).1,fun n hn l hl => (hh n hn l hl).1,
    fun n hn l hl => (hh n hn l hl).2⟩

def book := Classical.choice palette

lemma label_lt (h : Mature n) (hi : i ∈ inside n) :
    book.tag n i < colors i := (book.available n i).trans_le (h.colors hi)

end Erdos749.Timber
