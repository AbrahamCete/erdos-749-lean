import Erdos749.Layers
import Erdos749.GraphSelection

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-!
One complete extension step. Use `ways D P`, not a short-interval
occupancy condition on P, to control interactions with the past.
-/

theorem extend_packet {k p : ℕ} [Fact p.Prime] {D : Finset ℕ}
    (hD : D ⊆ range (p^2)) (hp : 2 < p) (hk : 2 < k)
    (he : Even k) (hs : 4*p^2 * D.card.choose k < p^k) (K : ℕ) :
    ∃ P : Finset ℕ, (∀ a ∈ P, 2*p^2 ≤ a ∧ a < (K+6)*p^2) ∧
      P.card ≤ 2*K*p ∧ (holes P ((K+6)*p^2)).card ≤ 23*p^2 ∧
      (∀ n, ways P P n ≤ 64*k*K) ∧ (∀ n, ways D P n ≤ 10*k) := by
  obtain ⟨S,hS,hc,hr,hm,hd⟩ := graph_selection hD hp hk he hs
  have ht : 0 < p^2 := by positivity
  exact ⟨packet S (p^2) K,fun _ ha => packet_span ht hS hd ha,
    (packet_size _ _ _).trans_eq (by rw [hc]),packet_holes ht hS hd K,
    packet_self ht hS hd hr K,packet_mixed ht hS hd hD hm K⟩

def cap (k K : ℕ) := 64*k*K + 20*k

lemma ways_zero {D S : Finset ℕ} {n : ℕ} (h : ∀ a ∈ D, ∀ b ∈ S, a+b ≠ n) :
    ways D S n = 0 := by
  by_contra! hh
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
  obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hp
  exact h _ ha _ hb he

lemma ways_separated {D P : Finset ℕ} {Q C S M : ℕ} (ht : S + 2*M ≤ C)
    (hD : D ⊆ range Q) (hP : ∀ a ∈ P, 2*Q ≤ a)
    (hr : ∀ n, ways D D n ≤ C)
    (hs : ∀ n, ways P P n ≤ S) (hm : ∀ n, ways D P n ≤ M)
    (n : ℕ) : ways (D ∪ P) (D ∪ P) n ≤ C := by
  apply (ways_union_left _ _ _ _).trans
  apply (Nat.add_le_add (ways_union _ _ _ _) (ways_union _ _ _ _)).trans
  rw [ways_comm P D]
  by_cases hn : n < 2*Q
  · have hh (S : Finset ℕ) : ways S P n = 0 := by
      exact ways_zero fun a _ b hb => by have := hP b hb; omega
    simpa [hh] using hr n
  · have hh : ways D D n = 0 := ways_zero fun a ha b hb => by
      have := mem_range.mp (hD ha)
      have := mem_range.mp (hD hb)
      omega
    rw [hh]
    linarith only [hs n, hm n, ht]

lemma ways_disjoint_stage {D P : Finset ℕ} {Q k K : ℕ}
    (hD : D ⊆ range Q) (hP : ∀ a ∈ P, 2*Q ≤ a)
    (hr : ∀ n, ways D D n ≤ cap k K)
    (hs : ∀ n, ways P P n ≤ 64*k*K) (hm : ∀ n, ways D P n ≤ 10*k)
    (n : ℕ) : ways (D ∪ P) (D ∪ P) n ≤ cap k K :=
  ways_separated (by unfold cap; linarith) hD hP hr hs hm n

lemma support_mono {D S : Finset ℕ} (h : D ⊆ S) : support D ⊆ support S :=
  image_mono total (product_subset_product h h)

lemma holes_mono {D S : Finset ℕ} (h : D ⊆ S) (n : ℕ) :
    (holes S n).card ≤ (holes D n).card :=
  card_le_card (sdiff_subset_sdiff Subset.rfl (support_mono h))

end Erdos749.Packets
