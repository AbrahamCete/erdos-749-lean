import Erdos749.TrapDetect

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A k-point hit consumes one of the k-subsets of the target slice.
Count the m-point inputs that can contain each of those k-subsets.
-/

def completions (H m k : ℕ) (T : Finset ℕ) :=
  (powersetCard (m-k) (range H \ T)).image (T ∪ ·)

def seen (D : Set ℕ) (H m k n : ℕ) :=
  (powersetCard k (conflict D n H)).biUnion (completions H m k)

lemma seen_mem (hf : F ⊆ range H) (he : F.card = m)
    (ht : k ≤ mixed D F n) : F ∈ seen D H m k n := by
  obtain ⟨T,hu,hc⟩ := exists_subset_card_eq (ht.trans (mixed_slice hf n))
  have hs : T ⊆ F := hu.trans inter_subset_left
  refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨hu.trans inter_subset_right,hc⟩,
    mem_image.mpr ⟨F \ T,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hs⟩⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hf ha,hb⟩
  · rw [card_sdiff_of_subset hs,he,hc]

lemma seen_card (hd : detects D E H m k) (hc : ∀ n, sumRep D n < k) (n : ℕ) :
    (seen D H m k n).card ≤ (m-1).choose k * (H-k).choose (m-k) := by
  have hh (T) (ht : T ∈ powersetCard k (conflict D n H)) :
      (completions H m k T).card ≤ (H-k).choose (m-k) := by
    obtain ⟨hu,he⟩ := mem_powersetCard.mp ht
    have hs : T ⊆ range H := hu.trans (filter_subset _ _)
    refine card_image_le.trans ?_
    rw [card_powersetCard,card_sdiff_of_subset hs,card_range,he]
  refine card_biUnion_le.trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,card_powersetCard,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (hd.small hc n))

theorem detects.cost (hd : detects D E H m k) (hc : ∀ n, sumRep D n < k)
    (hk : k ≤ m) (hm : m ≤ H) :
    H.choose k ≤ E.card * (m-1).choose k * m.choose k := by
  have hs : powersetCard m (range H) ⊆ E.biUnion (seen D H m k) := by
    intro F hf
    obtain ⟨hu,he⟩ := mem_powersetCard.mp hf
    obtain ⟨n,hn,ht⟩ := hd _ hu he.ge
    exact mem_biUnion.mpr ⟨n,hn,seen_mem hu he ht⟩
  have hh := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (fun n _ => seen_card hd hc n)))
  rw [card_powersetCard,card_range,sum_const,smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show m-k ≤ H-k by omega))
  rw [← Nat.choose_mul hk]
  exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)

end Erdos749.Trap
