import Erdos749.SplitFibre

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

open Shear (Table)
variable {k l K L n : ℕ} {w : Table} {u : Pair}

def part (w : Table) (k l n : ℕ) := (fibre w k l n).image (value w k l)

lemma originate (hu : u ∈ fibers (seq w) n) :
    ∃ k l, start ≤ k ∧ start ≤ l ∧ u ∈ part w k l n := by
  rcases u with ⟨a,d⟩
  obtain ⟨he,⟨k,hk,p,hp,rfl⟩,l,hl,q,hq,rfl⟩ := mem_fibers.mp hu
  exact ⟨k,l,hk,hl,mem_image.mpr ⟨(p,q),mem_filter.mpr
    ⟨mem_product.mpr ⟨hp,hq⟩,he⟩,rfl⟩⟩

lemma swap (hu : u ∈ part w k l n) : u.swap ∈ part w l k n := by
  obtain ⟨⟨a,d⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨hp,he⟩ := mem_filter.mp hx
  obtain ⟨ha,hd⟩ := mem_product.mp hp
  exact mem_image.mpr ⟨(d,a),mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,ha⟩,(Nat.add_comm _ _).trans he⟩,rfl⟩

lemma unique_lengths (hk : l ≤ k) (hK : L ≤ K)
    (hu : (part w k l n).Nonempty) (hv : (part w K L n).Nonempty) :
    k = K ∧ l = L := by
  obtain ⟨_,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  obtain ⟨a,ha,_⟩ := mem_image.mp hu
  obtain ⟨d,hd,_⟩ := mem_image.mp hv
  exact Shear.lengths hk hK ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)

lemma cover (hk : l ≤ k) (ha : (part w k l n).Nonempty) (hu : u ∈ fibers (seq w) n) :
    u ∈ part w k l n ∨ u ∈ part w l k n := by
  obtain ⟨K,L,_,_,hv⟩ := originate hu
  rcases le_total L K with h|h
  · obtain ⟨rfl,rfl⟩ := unique_lengths hk h ha ⟨_,hv⟩
    exact .inl hv
  · obtain ⟨rfl,rfl⟩ := unique_lengths hk h ha ⟨_,swap hv⟩
    exact .inr hv

lemma bound (hl : start ≤ l) (hk : l ≤ k) (ha : (part w k l n).Nonempty) :
    (fibers (seq w) n).card ≤ 4 := by
  rcases hk.eq_or_lt with he|he
  · subst l
    have hh : fibers (seq w) n ⊆ part w k k n :=
      fun _ hu => (cover le_rfl ha hu).elim id id
    exact (card_le_card hh).trans (card_image_le.trans (equal hl))
  have hh : fibers (seq w) n ⊆ part w k l n ∪ (part w k l n).image Prod.swap := by
    intro u hu
    rcases cover he.le ha hu with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨u.swap,swap h,rfl⟩)
  have hc : (part w k l n).card ≤ 2 := card_image_le.trans (unequal hl he)
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (card_image_le.trans hc)))

theorem ordered_cap (w n) : sumRep (seq w) n ≤ 4 := by
  rw [sumRep_eq]
  rcases (fibers (seq w) n).eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  obtain ⟨k,l,hk,hl,hv⟩ := originate hu
  rcases le_total l k with h|h
  · exact bound hl h ⟨u,hv⟩
  · exact bound hk h ⟨_,swap hv⟩

theorem shells : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 4) ∧
    ∀ k ≥ start, ∀ N ≥ Shear.base k, keep k ≤ (box A N).card := by
  obtain ⟨w,hw⟩ := Plan.choice outer_valid inner_valid
  exact ⟨seq w,ordered_cap w,fun k hk _ hn =>
    box_lower hk (hw k hk).1 (hw k hk).2 hn⟩

end Erdos749.Split
