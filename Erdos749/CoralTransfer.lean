import Erdos749.CoralRim

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Orchard

def arc (a b : Bool) (u v : F) : Arc :=
  if a then
    if b then ⟨-v,v*u,0,u⟩ else ⟨0,v*u,-1,u⟩
  else
    if b then ⟨v,-(v*u),1,0⟩ else ⟨v,0,1,-u⟩

lemma arc_valid {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (h : u ∈ cell 3 m)
    (g : v ∈ cell 3 m) (a b : Bool) : (arc a b u v).valid m := by
  have hc := Subfield.mul_mem _ g h
  cases a <;> cases b <;>
    simp [arc,Arc.valid,h,g,hc,hu,hv]

lemma arc_value {x y u v : F} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (a b : Bool) (h : (if a then x/u else u/x) + (if b then y/v else v/y) = 1) :
    let z := arc a b u v
    z.c*x + z.e ≠ 0 ∧ frac z.a z.b z.c z.e x = y := by
  cases a <;> cases b <;> simp only [arc,frac,Bool.false_eq_true,↓reduceIte] at *
  · have hn : x ≠ u := by
      intro he; rw [he,div_self hu] at h
      exact div_ne_zero hv hy (add_left_cancel (h.trans (add_zero 1).symm))
    rw [one_mul,← sub_eq_add_neg]
    refine ⟨sub_ne_zero.mpr hn, (div_eq_iff (sub_ne_zero.mpr hn)).mpr ?_⟩
    field_simp at h
    linear_combination h
  · rw [one_mul,add_zero]
    refine ⟨hx,(div_eq_iff hx).mpr ?_⟩
    field_simp at h
    linear_combination -h
  · have hn : u ≠ x := by
      intro he; rw [← he,div_self hu] at h
      exact div_ne_zero hv hy (add_left_cancel (h.trans (add_zero 1).symm))
    rw [neg_one_mul,neg_add_eq_sub]
    refine ⟨sub_ne_zero.mpr hn,(div_eq_iff (sub_ne_zero.mpr hn)).mpr ?_⟩
    field_simp at h
    linear_combination h
  · rw [zero_mul,zero_add]
    refine ⟨hu,(div_eq_iff hu).mpr ?_⟩
    field_simp at h
    linear_combination -h

namespace Cyclic
variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

def part (X : Finset F) : Finset (ZMod R) := univ.filter (fun x => c.w x ∈ X)

lemma letter {x : ZMod R} {X : Finset F} : x ∈ c.part X ↔ c.w x ∈ X := by simp [part]

omit [NeZero R] in
lemma gets (a : Bool) (z x : ZMod R) :
    c.w (flip a (z-x)) = if a then c.w x / c.w z else c.w z / c.w x := by
  cases a <;> simp [flip,c.sub]

theorem transfer {X Y : Finset F}
    (hB : ∀ z : Arc, z.valid m → (contacts X Y z).card ≤ B) :
    Bound (c.part X ×ˢ c.part Y) (c.rim h) (4*B) := by
  apply c.spread_rim
  intro a b t
  let z := arc a b (c.w t.1) (c.w t.2)
  apply le_trans _ (hB z (arc_valid (c.nz _) (c.nz _) (c.home _) (c.home _) _ _))
  apply card_le_card_of_injOn (fun x : Room R => c.w x.1)
  · intro x hx
    obtain ⟨hg,hx⟩ := mem_meet.mp hx
    obtain ⟨hl,hr⟩ := mem_product.mp hg
    have H := ((c.mem_cut h).mp hx).1
    rw [Prod.fst_sub,Prod.snd_sub,c.gets,c.gets] at H
    obtain ⟨hn,he⟩ := arc_value (c.nz _) (c.nz _) (c.nz _) (c.nz _) a b H
    exact mem_filter.mpr ⟨c.letter.mp hl,hn,he.symm ▸ (c.letter.mp hr)⟩
  · intro x hx y hy he
    have hh := c.inj he
    have hz : t-x = t-y := c.cut_inj h a b (mem_meet.mp hx).2 (mem_meet.mp hy).2
      (by dsimp only [Prod.fst_sub]; rw [hh])
    exact sub_right_inj.mp hz

end Cyclic

end Erdos749.Coral
