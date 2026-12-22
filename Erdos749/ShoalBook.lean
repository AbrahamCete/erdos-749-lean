import Erdos749.ShoalHalves

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Dial

variable {x y z : ZMod p}
variable [Fact p.Prime]

variable {a b k l H J u v s t ν : ZMod p} {c c₁ c₂ : Fin T} {f : Dye p T}
variable {U V : Finset (Word w)}

def menu (M R w : ℕ) (f : Dye p T) (ν : ZMod p) (c : Fin T) :=
  ((scales M ν ×ˢ grid p R) ×ˢ (bins M R f c ×ˢ taps p w)).image fun d =>
    Harbor.slide ((patch R d.1.1 d.1.2 d.2.1).image (write w)) d.2.2

lemma menu_mem : U ∈ menu M R w f ν c ↔
    ∃ k ∈ scales M ν, ∃ H ∈ grid p R, ∃ a : ZMod p, Labeled M R f c a ∧
      ∃ s ∈ taps p w, Harbor.slide ((patch R k H a).image (write w)) s = U := by
  constructor
  · intro hu
    obtain ⟨⟨⟨k,H⟩,⟨a,s⟩⟩,hh,he⟩ := mem_image.mp hu
    simp only [mem_product,mem_bins] at hh
    exact ⟨k,hh.1.1,H,hh.1.2,a,hh.2.1,s,hh.2.2,he⟩
  rintro ⟨k,hk,H,hH,a,ha,s,hs,rfl⟩
  exact mem_image.mpr ⟨((k,H),(a,s)),mem_product.mpr ⟨mem_product.mpr ⟨hk,hH⟩,
    mem_product.mpr ⟨mem_bins.mpr ha,hs⟩⟩,rfl⟩

lemma menu_small (hp : 2*p ≤ 2^w) (h : U ∈ menu M R w f ν c) : U.card ≤ 2^w := by
  obtain ⟨k,_,H,_,a,_,s,_,rfl⟩ := menu_mem.mp h
  rw [Harbor.slide_card]
  exact card_image_le.trans ((patch_size R k H a).trans (by omega))

section Layout
variable (h : Layout p M R T)
include h

lemma ways (w : ℕ) (f : Dye p T) (ν : ZMod p) (c : Fin T) :
    (menu M R w f ν c).card ≤ M^101 := by
  apply card_image_le.trans
  rw [card_product,card_product,card_product]
  have hb : (bins M R f c).card ≤ 2*M^48 := (card_filter_le ..).trans (grid_size h)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (scales_size M ν) (grid_size h))
    (Nat.mul_le_mul hb (taps_size p w))).trans
  rw [show 4*M^4*(2*M^48)*(2*M^48*32)=512*M^100 by ring,show M^101=M*M^100 by ring]
  exact Nat.mul_le_mul_right _ (le_trans (by decide : 512 ≤ 1024) h.base)

lemma crosses_aux (hp : 2*p ≤ 2^w) (hν : Certain M ν) (hk : k ∈ scales M ν)
    (hl : l ∈ scales M ν) (ha : Labeled M R f c₁ a) (hb : Labeled M R f c₂ b)
    (H J : ZMod p) (s t : Word w) : Bound
      (Harbor.slide ((patch R k H a).image (write w)) s)
      (Harbor.slide ((patch R l J b).image (write w)) t) (if c₁=c₂ then 2 else 1) := by
  by_cases hc : c₁=c₂
  · rw [ite_eq_left hc]
    exact bound_shift (lift_bound _ (write_equal hp)
      (bound_two a b H J R (hν.scale_pos hk) (hν.sum_pos hk hl))) s t
  rw [ite_eq_right hc]
  exact bound_shift (lift_bound _ (write_equal hp)
    (h.bound_one (hν.scale_pos hk) ha hb hc H J l)) s t

lemma crosses (hp : 2*p ≤ 2^w) (hν : Certain M ν) (hu : U ∈ menu M R w f ν c₁)
    (hv : V ∈ menu M R w f ν c₂) : Bound U V (if c₁=c₂ then 2 else 1) := by
  obtain ⟨k,hk,H,_,a,ha,s,_,hs⟩ := menu_mem.mp hu
  obtain ⟨l,hl,J,_,b,hb,t,_,ht⟩ := menu_mem.mp hv
  rw [← hs,← ht]
  exact crosses_aux h hp hν hk hl ha hb H J s t

theorem covers (hd : 2^w ≤ 4*p) (hf : Painted M R f) (hν : Certain M ν)
    (c : Fin T) (z : Word w) : ∃ U ∈ menu M R w f ν c, ∃ V ∈ menu M R w f ν c,
      ∃ x ∈ U, ∃ y ∈ V, x+y=z := by
  obtain ⟨H,hH,k,hk,l,hl,a,b,u,v,ha,hb,hu,hv,hx,hy⟩ :=
    h.aim hf hν c (breakUp p z).1 (breakUp p z).2
  have he : track k H u + track l 0 v = breakUp p z :=
    Prod.ext (by simpa only [track,Prod.fst_add,add_zero] using hx) hy
  obtain ⟨r,hr,s,hs,hh⟩ := settle hd he
  refine ⟨_,menu_mem.mpr ⟨k,hk,H,hH,a,ha,r,hr,rfl⟩,
    _,menu_mem.mpr ⟨l,hl,0,h.zero_grid,b,hb,s,hs,rfl⟩,_,?_,_,?_,hh⟩
  · rw [Harbor.mem_slide,add_sub_cancel_right]
    exact mem_image_of_mem _ (patched.mpr ⟨_,hu,rfl⟩)
  rw [Harbor.mem_slide,add_sub_cancel_right]
  exact mem_image_of_mem _ (patched.mpr ⟨_,hv,rfl⟩)

end Layout

structure Book (w T : ℕ) extends Dial.Album w T where
  aperture : ∀ c, ∀ U ∈ entry c, Aperture U

lemma book (h : 0 < T) (hw : 4*(Dial.wheel T)^49 ≤ 2^w) : Nonempty (Book w T) := by
  obtain ⟨p,R,hp,hl,ha,hb⟩ := Dial.working h hw
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := hl.mask
  obtain ⟨ν,hν⟩ := hl.pick
  refine ⟨⟨⟨menu (wheel T) R w f ν,ways hl w f ν,
    fun _ _ h => menu_small ha h,fun _ _ _ hu _ hv => crosses hl ha hν hu hv,
    covers hl hb hf hν⟩,?_⟩⟩
  intro c U h
  obtain ⟨k,hk,H,_,a,_,s,_,rfl⟩ := menu_mem.mp h
  exact ray ha (hν.scale_pos hk) a s

end Erdos749.Shoal
