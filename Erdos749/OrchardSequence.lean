import Erdos749.OrchardKit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {U : Finset (Stage c)} {f : Route c p} {e : ℕ}
variable {G N : ℕ}

namespace Kit
variable (q : Kit c p e)

lemma represented {z : ℕ × ℕ} (hz : z ∈ fibers (q.sequence f U) N) :
    ∃ T ∈ U, ∃ S ∈ U, T.n ≤ S.n ∧ ∃ x ∈ q.data T, ∃ y ∈ q.data S,
      q.emit f T x + q.emit f S y = N ∧
      (z = (q.emit f T x, q.emit f S y) ∨ z = (q.emit f S y, q.emit f T x)) := by
  obtain ⟨he, ⟨T, ht, x, hx, ha⟩, S, hs, y, hy, hb⟩ := mem_fibers.mp hz
  rw [ha, hb] at he
  rcases le_total T.n S.n with hn | hn
  · exact ⟨T, ht, S, hs, hn, x, hx, y, hy, he, .inl (Prod.ext ha hb)⟩
  exact ⟨S, hs, T, ht, hn, y, hy, x, hx, (add_comm _ _).trans he, .inr (Prod.ext ha hb)⟩

def row (f : Route c p) (T S : Stage c) (t : Tape p) (N : ℕ) :=
  (q.data T).filter fun x => t - x ∈ q.data S ∧ q.emit f T x + q.emit f S (t - x) = N

def value (f : Route c p) (T S : Stage c) (t x : Tape p) :=
  (q.emit f T x, q.emit f S (t - x))

lemma row_band (hf : Granted U q.g f) (ht : T ∈ U) (hs : S ∈ U) (t : Tape p) (N : ℕ) :
    Band T S q.g (f T) (f S) (q.X T) (q.X S) t (q.row f T S t N) := by
  refine ⟨fun _ h => (mem_filter.mp h).1, fun _ h => (mem_filter.mp h).2.1, ?_⟩
  intro x hx y hy
  obtain ⟨hx, hx', he⟩ := mem_filter.mp hx
  obtain ⟨hy, hy', he'⟩ := mem_filter.mp hy
  exact (q.emission hf ht hs hx hx' hy hy' (he.trans he'.symm)).2

lemma row_mixed (hf : Granted U q.g f) (ht : T ∈ U) (hs : S ∈ U)
    (hn : T.n < S.n) (hm : 64 * c.M ≤ G) (hj : 16 * c.J ≤ G) (t : Tape p) (N : ℕ) :
    (q.row f T S t N).card ≤ G := by
  have hh := q.row_band hf ht hs t N
  rcases le_or_gt T.n S.h with h | h
  · apply (Far.unblocked h (hf.live _ ht) (hf.live _ hs) (hf.clear _ ht _ hs h) hh).trans
    unfold Far.allowance; omega
  · exact (hh.near ⟨hn, h⟩ q.curve (by have := q.hp; omega) q.tag (q.colour T)).trans hj

theorem cap (hf : Granted U q.g f) (hm : 64 * c.M ≤ G) (hj : 16 * c.J ≤ G)
    (N : ℕ) : sumRep (q.sequence f U) N ≤ 2 * G := by
  rw [sumRep_eq]
  rcases (fibers (q.sequence f U) N).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  obtain ⟨T, ht, S, hs, hn, x, hx, y, hy, he, -⟩ := q.represented hz
  let V := (q.row f T S (x + y) N).image (q.value f T S (x + y))
  have hc : V.card ≤ (q.row f T S (x + y) N).card := card_image_le
  have put {a b} (ha : a ∈ q.data T) (hb : b ∈ q.data S)
      (e : q.emit f T a + q.emit f S b = N) :
      (q.emit f T a, q.emit f S b) ∈ V := by
    have hh := (q.emission hf ht hs hx hy ha hb (he.trans e.symm)).1
    have hs' : x + y - a = b := by rw [hh, add_sub_cancel_left]
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by rw [hs']; exact ⟨hb, e⟩⟩,
      by rw [value, hs']⟩
  have all {w} (hw : w ∈ fibers (q.sequence f U) N) :
      ∃ a ∈ q.data T, ∃ b ∈ q.data S, q.emit f T a + q.emit f S b = N ∧
        (w = (q.emit f T a, q.emit f S b) ∨ w = (q.emit f S b, q.emit f T a)) := by
    obtain ⟨R, -, L, -, hrl, a, ha, b, hb, e, ee⟩ := q.represented hw
    have hh := Cascade.lengths hn hrl (((add_comm _ _).trans he).trans
      ((add_comm _ _).trans e).symm)
    have h1 := Stage.unique hh.1
    have h2 := Stage.unique hh.2
    subst L R
    exact ⟨a, ha, b, hb, e, ee⟩
  rcases hn.eq_or_lt with hn | hn
  · have := Stage.unique hn
    subst T
    have hv : fibers (q.sequence f U) N ⊆ V := by
      intro w hw
      obtain ⟨a, ha, b, hb, e, rfl | rfl⟩ := all hw
      · exact put ha hb e
      · exact put hb ha ((add_comm _ _).trans e)
    have hh := (q.row_band hf hs hs (x + y) N).single q.curve (by have := q.hp; omega)
    exact (card_le_card hv).trans (hc.trans (hh.trans (by omega)))
  have hv : fibers (q.sequence f U) N ⊆ V ∪ V.image Prod.swap := by
    intro w hw
    obtain ⟨a, ha, b, hb, e, rfl | rfl⟩ := all hw
    · exact mem_union_left _ (put ha hb e)
    · exact mem_union_right _ (mem_image_of_mem Prod.swap (put ha hb e))
  have hh := hc.trans (q.row_mixed hf ht hs hn hm hj _ _)
  rw [two_mul]
  exact (card_le_card hv).trans
    ((card_union_le _ _).trans (Nat.add_le_add hh (card_image_le.trans hh)))

end Kit

end Erdos749.Orchard
