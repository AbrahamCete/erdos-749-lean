import Erdos749.DuneCurtain

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Canyon (encode encode_split low low_encode high_encode)
variable [NeZero N] [NeZero R] {D E : Finset (ZMod R)}
  {F G : ZMod R → Finset (ZMod N)}

def cat (D E : Finset (ZMod R)) (z : ZMod R) :=
  (Trellis.meet D E z).image (fun x => (x,z-x))

omit [NeZero R] in
lemma include_cat {x y : ZMod R} (hx : x ∈ D) (hy : y ∈ E) :
    (x,y) ∈ cat D E (x+y) :=
  mem_image.mpr ⟨x,mem_meet.mpr ⟨hx,by simpa⟩,by simp⟩

theorem down_bound (h : Bound D E K) (g : ∀ i j, Bound (F i) (G j) B) :
    Bound (down F D) (down G E) (2*K*B) := by
  intro z
  let L := Trellis.meet (down F D) (down G E) z
  let H (x : ZMod (N*R)) := (Canyon.high N R x,Canyon.high N R (z-x))
  let A := cat D E (Canyon.high N R z) ∪ cat D E (Canyon.high N R z-1)
  have he : A.card ≤ 2*K := (card_union_le ..).trans ((Nat.add_le_add
    (card_image_le.trans (h _)) (card_image_le.trans (h _))).trans_eq (two_mul _).symm)
  have hr (x) (hx : x ∈ L) : H x ∈ A := by
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    have hh := include_cat (mem_down.mp hx).1 (mem_down.mp hy).1
    rcases carry (add_sub_cancel x z) with he|he
    · exact mem_union_left _ (he ▸ hh)
    · exact mem_union_right _ (he ▸ hh)
  apply (count_rows (k:=B) L H A hr ?_).trans (Nat.mul_le_mul_right _ he)
  intro ij _
  apply le_trans _ (g ij.1 ij.2 (low N R z))
  apply card_le_card_of_injOn (low N R)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_cell.mp hx
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    rw [← he,← cut (add_sub_cancel x z)]
    exact mem_meet.mpr ⟨(mem_down.mp hx).2,by
      rw [add_sub_cancel_left]; exact (mem_down.mp hy).2⟩
  intro x hx y hy he
  exact separate he (congrArg Prod.fst ((mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm))

def rim (N R : ℕ) : Finset (ZMod (N*R)) := {0,-(N:ZMod (N*R))}

def lifted (F : ZMod R → Finset (ZMod N)) (D : Finset (ZMod R)) :=
  spreadBy (rim N R) (down F D)

omit [NeZero N] [NeZero R] in
lemma contains : down F D ⊆ lifted F D := by
  intro x hx
  exact spread_mem.mpr ⟨0,mem_insert_self ..,by rwa [sub_zero]⟩

theorem lifted_bound (h : Bound D E K) (g : ∀ i j, Bound (F i) (G j) B) :
    Bound (lifted F D) (lifted G E) (2*(2*(2*K*B))) :=
  spread_bound (down_bound h g) card_le_two

lemma offset {a b : ZMod N} {i j : ZMod R} {z : ZMod (N*R)}
    (hl : a+b = low N R z) (hu : i+j = Canyon.high N R z) :
    ∃ c ∈ rim N R, encode (a,i) + c + encode (b,j) = z := by
  obtain ⟨k,hk⟩ := word_wrap a b
  rw [hl] at hk
  let c := -((k.toNat*N:ℕ) : ZMod (N*R))
  have hc : c ∈ rim N R := by cases k <;> simp [c,rim]
  have he : i.val+j.val ≡ (Canyon.high N R z).val [MOD R] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hu)
  have he' := (ZMod.natCast_eq_natCast_iff ..).mpr (he.mul_left' N)
  have ha := congrArg (Nat.cast (R:=ZMod (N*R))) hk
  refine ⟨c,hc,?_⟩
  calc
    _ = ↑(a.val+b.val) + ↑(N*(i.val+j.val)) + c := by
      simp only [encode,Nat.mul_add,Nat.cast_add];abel
    _ = encode (low N R z,Canyon.high N R z) := by
      rw [ha,he']
      simp only [c,encode,Nat.cast_add]
      abel
    _ = z := encode_split z

theorem lifted_cover (h : Page.Covers D E) (g : ∀ i j, Page.Covers (F i) (G j)) :
    Page.Covers (lifted F D) (lifted G E) := by
  intro z
  obtain ⟨i,hi,j,hj,he⟩ := h (Canyon.high N R z)
  obtain ⟨a,ha,b,hb,hl⟩ := g i j (low N R z)
  obtain ⟨c,hc,ht⟩ := offset hl he
  refine ⟨encode (a,i)+c,spread_mem.mpr ⟨c,hc,?_⟩,encode (b,j),contains ?_,ht⟩
  · rw [add_sub_cancel_right]
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨a,ha,rfl⟩⟩
  exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨b,hb,rfl⟩⟩

end Erdos749.Dune
