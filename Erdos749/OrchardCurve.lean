import Erdos749.OrchardAvoid

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {s : Layout}
open Submodule
variable {D : ℕ}

def budget (D : ℕ) := (D + 1) * (((D + 1) * (D + 1)) ^ D * toll D) + 1

def Accept (D : ℕ) (g : ℕ → ZMod p) (n : ℕ) (a : ZMod p) :=
  ∀ d r, Dyad d → d * r = n → 0 < n → r ≤ D → ∀ s, Clean r s →
    (∀ i < r, (s i).b ≠ 0 → g (d * (s i).b) ≠ 0) → Safe g n d r s a

theorem choose_slope (hp : budget D < p) (n : ℕ) (g : ℕ → ZMod p) :
    ∃ a : ZMod p, a ≠ 0 ∧ Accept D g n a := by
  have opt (r : ℕ) (s : Layout) : ∃ B : Finset (Sky p), B.card ≤ toll D ∧
      ∀ a : ZMod p, prime p a ∉ B → ∀ d, Dyad d → d * r = n → 0 < n → r ≤ D →
        Clean r s → (∀ i < r, (s i).b ≠ 0 → g (d * (s i).b) ≠ 0) → Safe g n d r s a := by
    by_cases h : ∃ d, Dyad d ∧ d * r = n ∧ 0 < n ∧ r ≤ D ∧ Clean r s
    · obtain ⟨d, hd, he, hn, hr, hs⟩ := h
      obtain ⟨B, hc, hB⟩ := avoid g hd he hn hs hr
      refine ⟨B, hc, fun a ha b _ hb _ _ _ => ?_⟩
      have hh : 0 < r := Nat.pos_of_ne_zero fun h => by simp [← he, h] at hn
      have : b = d := Nat.eq_of_mul_eq_mul_right hh (hb.trans he.symm)
      subst b
      exact hB a ha
    exact ⟨∅, by simp, fun _ _ d hd he hn hr hs => (h ⟨d, hd, he, hn, hr, hs⟩).elim⟩
  choose B hc hB using opt
  let A := insert (0 : Sky p) ((range (D + 1)).biUnion fun r => (boards r).biUnion (B r))
  have ha : A.card ≤ budget D := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    apply card_biUnion_le.trans
    have hh (r : ℕ) (hr : r ∈ range (D + 1)) :
        ((boards r).biUnion (B r)).card ≤ ((D + 1) * (D + 1)) ^ D * toll D := by
      apply card_biUnion_le.trans
      exact (sum_le_card_nsmul _ _ _ fun i _ => hc r i).trans (by
        rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (boards_card (Nat.le_of_lt_succ (mem_range.mp hr))))
    exact (sum_le_card_nsmul _ _ _ hh).trans (by rw [smul_eq_mul, card_range])
  have hn : ¬ univ.image (prime p) ⊆ A := by
    intro h
    have h' := (card_le_card h).trans ha
    rw [card_image_of_injective _ (prime p).injective, card_univ, ZMod.card] at h'
    omega
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hn
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  refine ⟨a, fun h => hx' (by simp [A, h]), ?_⟩
  intro d r hd he hn' hr s hs
  apply hB r s a _ d hd he hn' hr hs
  intro h
  exact hx' (mem_insert_of_mem (mem_biUnion.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr),
    mem_biUnion.mpr ⟨s, hs.mem, h⟩⟩))

def coeff {D p : ℕ} [Fact p.Prime] (hp : budget D < p) (n : ℕ) : ZMod p :=
  (choose_slope hp n (fun j => if _hj : j < n then coeff hp j else 0)).choose
termination_by n

structure Curve (D : ℕ) (g : ℕ → ZMod p) : Prop where
  nz : ∀ i, g i ≠ 0
  safe : ∀ {d r n}, Dyad d → d * r = n → 0 < n → r ≤ D → ∀ {s}, Clean r s →
    (∀ i < r, (s i).b < r) → Safe g n d r s (g n)

theorem curve (hp : budget D < p) : Curve D (coeff hp) := by
  have h (n : ℕ) : coeff hp n ≠ 0 ∧
      Accept D (fun j => if j < n then coeff hp j else 0) n (coeff hp n) := by
    have eq : coeff hp n =
        (choose_slope hp n (fun j => if j < n then coeff hp j else 0)).choose := by
      rw [coeff]
    rw [eq]
    exact (choose_slope hp n _).choose_spec
  refine ⟨fun i => (h i).1, ?_⟩
  intro d r n hd he hn hr s hs hl t T ht ht'
  apply (h n).2 d r hd he hn hr s hs _ t T ht
  · intro x hx y hy i hi
    have hh := ht' x hx y hy i hi
    have hj : d * (s i).b < n := (Nat.mul_lt_mul_of_pos_left (hl i hi) hd.pos).trans_eq he
    simpa only [mix, deck, hj, ↓reduceIte] using hh
  · intro i hi _
    have hj := (Nat.mul_lt_mul_of_pos_left (hl i hi) hd.pos).trans_eq he
    simpa only [hj, ↓reduceIte] using (h (d * (s i).b)).1

end Erdos749.Orchard
