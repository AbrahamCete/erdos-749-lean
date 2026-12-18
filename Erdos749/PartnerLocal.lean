import Erdos749.PartnerPairs

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The construction needs only square-root local occupancy,
not a bound on self-representations. We record two sufficient criteria. -/

structure sparse (D : Set ℕ) (c : ℕ) : Prop where
  head : ∀ L, (box D (2*L^2)).card ≤ c*L
  slice : ∀ n L, (conflict D n (2*L^2)).card ≤ c*L

lemma local_size (hf : F ⊆ range (2*L^2)) (hc : ∀ n, ways F F n ≤ c) :
    F.card ≤ (2*c+1)*L := by
  have hh : Set.MapsTo Erdos749.total (F ×ˢ F : Finset Pair) (range (4*L^2)) := by
    intro v hv
    obtain ⟨hx,hy⟩ := mem_product.mp hv
    have := mem_range.mp (hf hx)
    have := mem_range.mp (hf hy)
    exact mem_range.mpr (by unfold Erdos749.total; omega)
  have he : F.card^2 ≤ 4*L^2*c := by
    rw [sq,← card_product,card_eq_sum_card_fiberwise hh]
    exact (sum_le_sum (s := range (4*L^2)) (fun s _ => hc s)).trans
      (by rw [sum_const,card_range,smul_eq_mul])
  have hu : F.card^2 ≤ ((2*c+1)*L)^2 := by
    nlinarith only [he,Nat.mul_le_mul_right (L^2) (show 4*c ≤ (2*c+1)^2 by nlinarith)]
  exact le_of_not_gt fun h => hu.not_gt (Nat.pow_lt_pow_left h (by decide))

lemma slice_data (D : Set ℕ) (n N : ℕ) :
    (reflected (conflict D n N) n : Set ℕ) ⊆ D ∧
    (reflected (conflict D n N) n).card = (conflict D n N).card ∧
    (∀ x ∈ reflected (conflict D n N) n, x ≤ n) ∧
    conflict D n N ⊆ reflected (reflected (conflict D n N) n) n := by
  have hh (x : ℕ) (hx : x ∈ conflict D n N) : x ≤ n := (mem_filter.mp hx).2.1
  refine ⟨?_,card_image_of_injOn ?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2.2
  · intro x hx y hy he
    have := hh x hx
    have := hh y hy
    dsimp at he
    omega
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact Nat.sub_le _ _
  · intro x hx
    exact mem_image.mpr ⟨n-x,mem_image.mpr ⟨x,hx,rfl⟩,Nat.sub_sub_self (hh x hx)⟩

theorem of_cap (hd : ∀ n, sumRep D n ≤ c) : sparse D (2*c+1) := by
  refine ⟨fun L => local_size (box_range _ _) (Fourth.subset_cap hd
    (fun _ hx => (mem_box.mp hx).2)),?_⟩
  intro n L
  obtain ⟨hs,_,ht,hf⟩ := slice_data D n (2*L^2)
  have hh := Flag.reflected_bound (Fourth.subset_cap hd hs) ht ht
  exact local_size (filter_subset _ _) (fun s => (ways_mono hf hf s).trans (hh.finite s))

end Erdos749.Trap.Partner
