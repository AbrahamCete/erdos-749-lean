import Erdos749.DuneSides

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
variable [NeZero N] [NeZero R]

def upper (D E : Finset (ZMod R)) (z : ZMod R) :=
  Trellis.meet D E z ∪ Trellis.meet D E (z-1)

variable {D E : Finset (ZMod R)} {x y z : ZMod (N*R)}
  {X : Finset (ZMod N)} {Y : ZMod N → Finset (ZMod R)}
  {F G : ZMod R → Finset (ZMod N)}

lemma ledge (h : x+y=z) (hx : Canyon.high N R x ∈ D) (hy : Canyon.high N R y ∈ E) :
    Canyon.high N R x ∈ upper D E (Canyon.high N R z) := by
  rcases carry h with hh|hh
  · exact mem_union_left _ (mem_meet.mpr ⟨hx,by rw [← hh,add_sub_cancel_left];exact hy⟩)
  · exact mem_union_right _ (mem_meet.mpr ⟨hx,by rw [← hh,add_sub_cancel_left];exact hy⟩)

omit [NeZero R] in
lemma upper_bound (h : Bound D E K) (z : ZMod R) : (upper D E z).card ≤ 2*K :=
  (card_union_le ..).trans ((Nat.add_le_add (h z) (h (z-1))).trans_eq (two_mul _).symm)

def curtain (X : Finset (ZMod N)) (Y : ZMod N → Finset (ZMod R))
    (D : Finset (ZMod R)) (v i : ZMod R) :=
  X.filter fun x => i ∈ upper D (Y x) v

omit [NeZero N] in
lemma rule (X : Finset (ZMod N)) (v : ZMod R) (h : ∀ x ∈ X, Bound D (Y x) K) :
    Stencil X (curtain X Y D v) (2*K) := by
  refine ⟨fun _ => filter_subset ..,?_⟩
  intro x hx
  have he (i : ZMod R) : x ∈ curtain X Y D v i ↔ i ∈ upper D (Y x) v := by
    simp [curtain,hx]
  simp only [he]
  rw [tick_total,filter_mem_eq_inter,univ_inter]
  exact_mod_cast upper_bound (h _ hx) v

lemma entry (X : Finset (ZMod N)) (Y : ZMod N → Finset (ZMod R))
    (F : ZMod R → Finset (ZMod N)) (D : Finset (ZMod R)) (z : ZMod (N*R)) :
    mixed (up X Y) (down F D) z ≤
      ∑ i, mixed (curtain X Y D (Canyon.high N R z) i) (F i) (low N R z) := by
  let L := Trellis.meet (up X Y) (down F D) z
  let H (x : ZMod (N*R)) := Canyon.high N R (z-x)
  have he : L.card = ∑ i, (Trellis.cell L H i).card :=
    by
    let : DecidableEq (ZMod R) := fun _ _ => Classical.propDecidable _
    exact card_eq_sum_card_fiberwise (f:=H) (s:=L) (t:=univ) (fun _ _ => mem_univ _)
  change L.card ≤ _
  rw [he]
  apply sum_le_sum
  intro i _
  apply card_le_card_of_injOn (low N R)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_cell.mp hx
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    obtain ⟨hu₀,hu₁⟩ := mem_up.mp hx
    obtain ⟨hv₀,hv₁⟩ := mem_down.mp hy
    subst i
    apply mem_meet.mpr
    refine ⟨mem_filter.mpr ⟨hu₀,ledge (sub_add_cancel z x) hv₀ hu₁⟩,?_⟩
    rw [← cut (add_sub_cancel x z),add_sub_cancel_left]
    exact hv₁
  intro x hx y hy he
  have ht := (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm
  have hl : low N R (z-x) = low N R (z-y) := by
    rw [Canyon.bottom,Canyon.bottom,map_sub,map_sub,← Canyon.bottom (z:=x),
      ← Canyon.bottom (z:=y),he]
  exact sub_right_inj.mp (separate hl ht)

end Erdos749.Dune
