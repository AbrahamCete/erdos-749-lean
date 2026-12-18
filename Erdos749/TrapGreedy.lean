import Erdos749.CubeReuse
import Erdos749.TrapConflicts

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def excluded (F : Finset ℕ) :=
  F ∪ ((F ×ˢ F).image (fun p => (p.1+p.2)/2)) ∪
    (((F ×ˢ F) ×ˢ F).image (fun p => p.1.1 + p.1.2 - p.2))

lemma excluded_card (F : Finset ℕ) :
    (excluded F).card ≤ F.card + F.card^2 + F.card^3 := by
  refine (card_union_le _ _).trans ?_
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans ?_) _)) (card_image_le.trans ?_)
  · rw [card_product,sq]
  · rw [card_product,card_product,pow_succ,sq]

lemma sidon_more (h : Cube.Sidon F) (hx : a ∉ excluded F) :
    Cube.Sidon (insert a F : Finset ℕ) := by
  have hh (x : ℕ) (h₁ : x ∈ F) (y : ℕ) (h₂ : y ∈ F) : a+a ≠ x+y := by
    intro he
    exact hx (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h₁,h₂⟩,by dsimp; omega⟩)))
  have ht (x : ℕ) (h₁ : x ∈ F) (y : ℕ) (h₂ : y ∈ F) (z : ℕ) (h₃ : z ∈ F) :
      a+z ≠ x+y := by
    intro he
    exact hx (mem_union_right _
      (mem_image.mpr ⟨((x,y),z),mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,h₃⟩,by dsimp; omega⟩))
  intro x hx y hy z hz w hw he
  rcases mem_insert.mp hx with rfl|hX <;> rcases mem_insert.mp hy with rfl|hY <;>
    rcases mem_insert.mp hz with rfl|hZ <;> rcases mem_insert.mp hw with rfl|hW
  all_goals try omega
  all_goals first
    | exact h _ hX _ hY _ hZ _ hW he
    | exact (hh _ hX _ hY (by omega)).elim
    | exact (hh _ hZ _ hW (by omega)).elim
    | exact (ht _ hX _ hY _ hZ (by omega)).elim
    | exact (ht _ hX _ hY _ hW (by omega)).elim
    | exact (ht _ hZ _ hW _ hX (by omega)).elim
    | exact (ht _ hZ _ hW _ hY (by omega)).elim

def radius (m : ℕ) := 8*(m+1)^2

lemma room_left (m : ℕ) :
    m + m^2 + m^3 + m^2 * (2*(3*radius m)) < radius m ^ 2 := by
  unfold radius
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4)]

structure Candidate (D : Set ℕ) (F : Finset ℕ) : Prop where
  sidon : Cube.Sidon F
  mix : compatible D F 2
  size : F ⊆ range (64*F.card^4)

lemma Candidate.empty (D : Set ℕ) : Candidate D ∅ := by
  refine ⟨by simp [Cube.Sidon],?_,empty_subset _⟩
  apply compatible.of_test
  intro T _ ht _
  have : T ⊆ (∅ : Finset ℕ) := fun _ h => ht _ h
  simp [subset_empty.mp this]

theorem Candidate.next (hd : ∀ n, sumRep D n ≤ 3) (h : Candidate D F) :
    ∃ G : Finset ℕ, F ⊆ G ∧ G.card = F.card+1 ∧ Candidate D G := by
  let L := radius F.card
  have hu : (excluded F ∪ forbids D F (L^2)).card < (range (L^2)).card := by
    rw [card_range]
    exact ((card_union_le _ _).trans
      (Nat.add_le_add (excluded_card F) (forbids_card hd F L))).trans_lt (room_left _)
  obtain ⟨a,ha,hh⟩ := exists_mem_notMem_of_card_lt_card hu
  have he : a ∉ excluded F := fun h => hh (mem_union_left _ h)
  have hf : a ∉ F := fun h => he (mem_union_left _ (mem_union_left _ h))
  have hs : (insert a F).card = F.card+1 := card_insert_of_notMem hf
  refine ⟨insert a F,subset_insert _ _,hs,sidon_more h.sidon he,
    new_safe hd h.mix (mem_range.mp ha) (fun h => hh (mem_union_right _ h)),?_⟩
  rw [hs]
  exact insert_subset (by rwa [← show L^2=64*(F.card+1)^4 by unfold L radius; ring])
    (h.size.trans (range_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))))

end Erdos749.Trap
