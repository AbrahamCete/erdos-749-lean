import Erdos749.Inflation

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
Choose one of the two carries separately for each residue. This costs
one initial hole per residue, rather than doubling the old hole count.
-/

variable {L : Slopes p} {D : Finset ℕ} {n M t r : ℕ}

lemma join (hr : r ∈ support (digit L)) (ht : t ∈ support D) :
    r + modulus p * t ∈ support (inflate L D) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_support.mp hr
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_support.mp ht
  exact mem_support.mpr ⟨_,mem_biUnion.mpr ⟨_,hu,mem_image.mpr ⟨_,hx,rfl⟩⟩,
    _,mem_biUnion.mpr ⟨_,hv,mem_image.mpr ⟨_,hy,rfl⟩⟩,by ring⟩

def skipped (L : Slopes p) (n : ℕ) :=
  n / modulus p + if n % modulus p ∈ support (digit L) then 1 else 0

def spoiled (D : Finset ℕ) (M : ℕ) := insert 0 ((holes D M).image Nat.succ)

lemma spoiled_card (D : Finset ℕ) (M : ℕ) :
    (spoiled D M).card ≤ (holes D M).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

lemma skipped_mem (hn : n ∈ holes (inflate L D) (M * modulus p)) :
    skipped L n ∈ spoiled D M := by
  obtain ⟨hl,hh⟩ := mem_sdiff.mp hn
  have ht := (Nat.div_lt_iff_lt_mul mod_pos).mpr (mem_range.mp hl)
  rw [skipped,spoiled]
  split
  next hr =>
    refine mem_insert_of_mem (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_range.mpr ht,?_⟩,rfl⟩)
    intro hs
    have := join hr hs
    rw [Nat.mod_add_div] at this
    exact hh this
  next hr =>
    rw [add_zero]
    have hv := (digit_covers L (Nat.mod_lt n mod_pos)).resolve_left hr
    by_cases hz : n/modulus p = 0
    · exact mem_insert.mpr (.inl hz)
    · refine mem_insert_of_mem (mem_image.mpr ⟨n/modulus p-1,
        mem_sdiff.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) ht),?_⟩,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)⟩)
      intro hs
      have := join hv hs
      have he : n%modulus p + modulus p + modulus p * (n/modulus p-1) = n := by
        rw [add_assoc, add_comm (modulus p), ← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hz),Nat.mod_add_div]
      exact hh (he ▸ this)

theorem inflate_holes (L : Slopes p) (D : Finset ℕ) (M : ℕ) :
    (holes (inflate L D) (M * modulus p)).card ≤ ((holes D M).card + 1) * modulus p := by
  have hc : ((spoiled D M) ×ˢ range (modulus p)).card ≤ ((holes D M).card + 1)*modulus p := by
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (spoiled_card D M)
  apply le_trans _ hc
  refine card_le_card_of_injOn (fun n => (skipped L n,n%modulus p)) ?_ ?_
  · intro n hn
    exact mem_product.mpr ⟨skipped_mem hn,mem_range.mpr (Nat.mod_lt _ mod_pos)⟩
  · intro x _ y _ he
    simp only [Prod.mk.injEq,skipped] at he
    obtain ⟨hd,hr⟩ := he
    rw [hr] at hd
    have ht := Nat.add_right_cancel hd
    have hh := Nat.mod_add_div x (modulus p)
    rw [hr,ht] at hh
    exact hh.symm.trans (Nat.mod_add_div y (modulus p))

end Erdos749.Packets.Lift
