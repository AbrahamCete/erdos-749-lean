import Erdos749.CoralTransfer

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

lemma hue_neg_one {h : 2 ∣ R} (h4 : 4 ∣ R) (c : Cyclic m R) {x : ZMod R}
    (hx : c.w x = -1) : hue h x = 0 := by
  have he : x+x = 0 := c.eq_one.mp (by rw [c.add,hx];ring)
  let f := ZMod.castHom h4 (ZMod 4)
  have ht : f x + f x = 0 := by rw [← map_add,he,map_zero]
  let g := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hg : ∀ y : ZMod 4, y+y=0 → g y = 0 := by unfold g; decide
  have hi := hg _ ht
  change (g.comp f) x = 0 at hi
  unfold g f at hi
  rw [ZMod.castHom_comp] at hi
  exact hi

lemma color_ratio (h : 2 ∣ R) (x : Room R) :
    color h x = hue h (x.1-x.2) := by simp [color,sub_eq_add_neg]

lemma hue_opp {h : 2 ∣ R} (h4 : 4 ∣ R) (c : Cyclic m R)
    {x y : Room R} {i : ZMod R} (hi : hue h i = 1)
    (he : c.w y.1 / c.w y.2 = -(c.w x.1/c.w x.2)/c.w i) :
    color h y + color h x = 1 := by
  have hh : c.w ((y.1-y.2)+i-(x.1-x.2)) = -1 := by
    rw [c.sub,c.add,c.sub,c.sub,he,div_mul_cancel₀ _ (c.nz _),
      neg_div,div_self (div_ne_zero (c.nz _) (c.nz _))]
  have hf := hue_neg_one (h := h) h4 c hh
  rw [map_sub,map_add,hi,sub_eq_zero] at hf
  rw [color_ratio,color_ratio,← hf]
  exact (by decide : ∀ z : ZMod 2, z+(z+1) = 1) _

namespace Cyclic
variable (c : Cyclic m R)

def ratio (r s : F) := r*(1-s)/(s*(r-1))

lemma flip_ratio {r s : F} (hr : r ≠ 0) (hs : s ≠ 0) (h : r ≠ 1) :
    ratio r⁻¹ s = -ratio r s / r := by
  have hk : r⁻¹-1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  have hh := sub_ne_zero.mpr h
  unfold ratio
  field_simp
  ring

lemma pick {i j : ZMod R} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ∃ x : Room R, c.w x.1+c.w x.2 = 1 ∧ c.w (x.1-i)+c.w (x.2-j) = 1 ∧
        c.w x.1/c.w x.2 = ratio (c.w i) (c.w j) := by
  let r := c.w i
  let s := c.w j
  have hr : r ≠ 0 := c.nz _
  have hs : s ≠ 0 := c.nz _
  have hl : r - 1 ≠ 0 := sub_ne_zero.mpr (mt c.eq_one.mp hi)
  have hw : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt c.eq_one.mp hj))
  have hd : r - s ≠ 0 := sub_ne_zero.mpr (c.inj.ne hij)
  have hm := Subfield.sub_mem _ (c.home i) (c.home j)
  obtain ⟨x,hx⟩ := c.onto (r*(1-s)/(r-s))
    (Subfield.div_mem _ (Subfield.mul_mem _ (c.home i) (Subfield.sub_mem _
      (Subfield.one_mem _) (c.home j))) hm) (div_ne_zero (mul_ne_zero hr hw) hd)
  obtain ⟨y,hy⟩ := c.onto (s*(r-1)/(r-s))
    (Subfield.div_mem _ (Subfield.mul_mem _ (c.home j) (Subfield.sub_mem _
      (c.home i) (Subfield.one_mem _))) hm) (div_ne_zero (mul_ne_zero hs hl) hd)
  refine ⟨(x,y),?_,?_,?_⟩
  · dsimp only; rw [hx,hy]; field_simp; ring
  · change c.w (x-i) + c.w (y-j) = 1
    rw [c.sub,c.sub,hx,hy]
    change r*(1-s)/(r-s)/r + s*(r-1)/(r-s)/s = 1
    field_simp; ring
  · dsimp only; rw [hx,hy,div_div_div_cancel_right₀ hd]; rfl

end Cyclic

end Erdos749.Coral
