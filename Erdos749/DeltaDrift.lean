import Erdos749.DeltaCrest

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Additive drift along a single adaptively selected branch.
One low hit is forced to have a large continuation; every other
one has at least one, since each high fibre covers. -/

variable [NeZero M] [NeZero N]
variable {A B : Finset (ZMod M)} {U V : ZMod M → Finset (ZMod N)}
variable {z : ZMod (M*N)} {x : ZMod M} {u : ZMod N}

theorem split (z : ZMod (M*N)) :
    mixed (layer A U) (layer B V) z =
      ∑ x ∈ meet A B (low M N z), mixed (U x) (V (low M N z-x)) (aim z x) := by
  let row (x : ZMod M) := meet (U x) (V (low M N z-x)) (aim z x)
  have he : meet (layer A U) (layer B V) z =
      layer (meet A B (low M N z)) row := by
    refine Subset.antisymm (slice z) ?_
    intro t ht
    obtain ⟨x,hx,u,hu,rfl⟩ := in_layer.mp ht
    obtain ⟨ha,hb⟩ := mem_meet.mp hx
    obtain ⟨hs,ht⟩ := mem_meet.mp hu
    exact mem_meet.mpr ⟨in_layer.mpr ⟨_,ha,_,hs,rfl⟩,
      in_layer.mpr ⟨_,hb,_,ht,by
        rw [eq_sub_iff_add_eq,add_comm]
        exact (join_eq (add_sub_cancel ..)).mpr (add_sub_cancel ..)⟩⟩
  rw [mixed,he,layer_size]
  rfl

lemma steer {z : ZMod M} (x : ZMod M) (u : ZMod N) :
    ∃ t : ZMod (M*N), low M N t = z ∧ aim t x = u := by
  refine ⟨join x u + join (z-x) (0 : ZMod N),?_,?_⟩
  · rw [map_add,low_join,low_join,add_sub_cancel]
  have h : x+(z-x) = low M N (join x u + join (z-x) (0 : ZMod N)) := by
    rw [map_add,low_join,low_join]
  rw [aim,← h,add_sub_cancel,← (join_eq h).mp rfl,add_zero]

lemma one_hit {G : Type} [AddCommGroup G] {S T : Finset G} (h : Covers S T) (z : G) :
    1 ≤ mixed S T z := by
  obtain ⟨x,hx,y,hy,he⟩ := h z
  exact card_pos.mpr ⟨x,mem_meet.mpr ⟨hx,by rw [← he,add_sub_cancel_left]; exact hy⟩⟩

lemma advance {z x : ZMod M} (hx : x ∈ meet A B z)
    (hu : k+1 ≤ mixed (U x) (V (z-x)) u)
    (hh : ∀ a ∈ A, ∀ b ∈ B, Covers (U a) (V b)) :
    ∃ t, low M N t = z ∧ mixed A B z + k ≤ mixed (layer A U) (layer B V) t := by
  obtain ⟨t,ht,ht'⟩ := steer (z := z) x u
  refine ⟨t,ht,?_⟩
  rw [split,ht,← add_sum_erase _ _ hx,ht']
  have hb : ((meet A B z).erase x).card ≤
      ∑ a ∈ (meet A B z).erase x, mixed (U a) (V (z-a)) (aim t a) := by
    rw [← Nat.mul_one ((meet A B z).erase x).card,← smul_eq_mul ((meet A B z).erase x).card 1,
      ← sum_const]
    apply sum_le_sum
    intro a ha
    obtain ⟨hl,hr⟩ := mem_meet.mp (mem_erase.mp ha).2
    exact one_hit (hh _ hl _ hr) _
  have hr := card_erase_add_one hx
  unfold mixed at *
  omega

variable {G : Type} [AddCommGroup G] {D E : Finset G}

lemma slide_count (D E : Finset G) (a b z : G) :
    mixed D E z ≤ mixed (slides D a) (slides E b) (z+a+b) := by
  apply card_le_card_of_injOn (fun x => x+a)
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_meet.mp hx
    exact mem_meet.mpr ⟨mem_image.mpr ⟨x,hl,rfl⟩,mem_image.mpr ⟨_,hr,by change z-x+b = z+a+b-(x+a); abel⟩⟩
  exact fun _ _ _ _ h => add_right_cancel h

end Erdos749.Delta
