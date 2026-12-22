import Erdos749.ReefDrizzle

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y S T : Finset ℕ}
lemma block_sum [NeZero M] (h : Complete R X) (hr : 0 < R) (Y : Finset ℕ) :
    R*(residues M Y + residues M Y).card ≤
    (residues (R*M) (stack R X Y) + residues (R*M) (stack R X Y)).card := by
  choose x hx y hy he using h
  let f (z : ℕ × ZMod M) := (↑(x z.1 + y z.1 + R*z.2.val) : ZMod (R*M))
  have hi : (range R ×ˢ (residues M Y + residues M Y)).card =
      R*(residues M Y + residues M Y).card := by rw [card_product,card_range]
  rw [←hi]
  apply card_le_card_of_injOn f
  · rintro ⟨t,z⟩ hu
    obtain ⟨a,ha,b,hb,hh⟩ := mem_add.mp (mem_product.mp hu).2
    obtain ⟨u,h1,rfl⟩ := mem_image.mp ha
    obtain ⟨v,h2,rfl⟩ := mem_image.mp hb
    refine mem_add.mpr ⟨_,mem_image_of_mem _ (stack_mem.mpr ⟨_,hx t,u,h1,rfl⟩),
      _,mem_image_of_mem _ (stack_mem.mpr ⟨_,hy t,v,h2,rfl⟩),?_⟩
    have hu : u+v ≡ z.val [MOD M] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hh)
    have hg := (hu.mul_left' R).add_left (x t + y t)
    rw [show x t + y t + R*(u+v)=(x t+R*u)+(y t+R*v) by ring] at hg
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hg
  · rintro ⟨a,z⟩ ha ⟨b,w⟩ hb hzw
    have hh : x a+y a+R*z.val ≡ x b+y b+R*w.val [MOD R*M] :=
      (ZMod.natCast_eq_natCast_iff ..).mp hzw
    have ht : x a+y a ≡ x b+y b [MOD R] := by
      simpa [Nat.ModEq] using hh.of_dvd (dvd_mul_right ..)
    have he' : a=b := ((he a).symm.trans (ht.trans (he b))).eq_of_lt_of_lt
      (mem_range.mp (mem_product.mp ha).1) (mem_range.mp (mem_product.mp hb).1)
    subst b
    exact Prod.ext rfl (ZMod.val_injective M
      ((Nat.ModEq.mul_left_cancel' hr.ne' (hh.add_left_cancel' _)).eq_of_lt_of_lt
        z.val_lt w.val_lt))

lemma Dense.stack (h : Dense M Y s) (hX : Complete R X) (hr : 0 < R) (hm : 0 < M) :
    Dense (R*M) (Reef.stack R X Y) s := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let _ : NeZero R := ⟨hr.ne'⟩
  intro i hi
  rw [←res_down hi,←drop_add hi]
  apply drop_density hi
  refine (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (block_sum hX hr Y) _)).trans ?_
  rw [← Nat.mul_sub,mul_left_comm]
  exact Nat.mul_le_mul_left _ (h M dvd_rfl)

lemma Complete.dense (h : Complete R X) (hr : 0 < R) (s : ℕ) : Dense R X s := by
  intro i hi
  let _ : NeZero i := ⟨(Nat.pos_of_dvd_of_pos hi hr).ne'⟩
  have hh : residues i X + residues i X = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨x,hx,y,hy,he⟩ := h z.val
    exact mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by
      rw [← Nat.cast_add,(ZMod.natCast_eq_natCast_iff ..).mpr (he.of_dvd hi),
        ZMod.natCast_zmod_val]⟩
  rw [hh,card_univ,ZMod.card,Nat.sub_self,mul_zero];omega

end Erdos749.Reef
