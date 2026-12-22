import Erdos749.CoralCrown

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

namespace Cyclic
variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

lemma cover_adjusted (h4 : 4 ∣ R) {i j : ZMod R}
    (hi : hue h i = 1) (hj : hue h j = 0) (hn : j ≠ 0) :
    ∃ u ∈ c.rim h, (i,j) - u ∈ c.rim h := by
  have he (v : ZMod R) (hv : hue h v = 1) : v ≠ 0 ∧ v ≠ j := by
    constructor
    · intro he; rw [he,map_zero] at hv; exact zero_ne_one hv
    · intro he; rw [he,hj] at hv; exact zero_ne_one hv
  obtain ⟨hl,hr⟩ := he i hi
  obtain ⟨hl',hr'⟩ := he (-i) (by simp [hi])
  obtain ⟨x,hx,hx',ux⟩ := c.pick hl hn hr
  obtain ⟨y,hy,hy',uy⟩ := c.pick hl' hn hr'
  have hc : color h y + color h x = 1 := by
    apply hue_opp h4 c hi
    rw [ux,uy,c.neg,flip_ratio (c.nz _) (c.nz _) (mt c.eq_one.mp hl)]
  have split : ∀ a b : ZMod 2, a+b=1 → a=0 ∨ b=0 := by decide
  rcases split _ _ hc with H | H
  · exact c.cover_sign h hi hj true y hy hy' H
  · exact c.cover_sign h hi hj false x hx hx' H

def crown := spreadBy (fee R) (c.rim h)

theorem crown_cover (h4 : 4 ∣ R) : Covers (c.crown h) (c.crown h) := by
  intro t
  obtain ⟨f,hf,hi,hj,hn⟩ := adjust h h4 t
  obtain ⟨x,hx,hy⟩ := c.cover_adjusted h h4 hi hj hn
  refine ⟨x+f,Trident.spread_mem.mpr ⟨f,hf,by rwa [add_sub_cancel_right]⟩,
    t-f-x,Trident.spread_mem.mpr ⟨0,?_,?_⟩,by abel⟩
  · exact mem_product.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩
  · rw [sub_zero]; exact hy

theorem crown_bound : Bound (c.crown h) (c.crown h) 2048 :=
  Trident.spread_bound (c.rim_bound h) (fee_card R)

theorem crown_mixed {X Y : Finset F}
    (hB : ∀ z : Arc, z.valid m → (contacts X Y z).card ≤ B) :
    Bound (c.part X ×ˢ c.part Y) (c.crown h) (32*B) := by
  intro z
  exact (Trident.spread_limit (c.transfer h hB) _ _).trans
    ((Nat.mul_le_mul_right _ (fee_card R)).trans_eq (by ring))

end Cyclic

end Erdos749.Coral
