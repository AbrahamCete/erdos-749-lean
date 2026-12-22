import Erdos749.SoundGlass

/-! An arbitrary affine subspace arising from a historical correction
can be put in the catalogue. For widths beyond the first place the
fibre multiplicity is paid separately. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}
variable {K : Type} [Field K] [Fintype K] {N c : ℕ}

open Polynomial Glass
variable {H : Place K h} {d : Dial K (period h)} {A : Finset K}

lemma add_box {p q : Word} (hp : p ∈ box a) (hq : q ∈ box a) : p+q ∈ box a :=
  mem_box.mpr ((degree_add_le ..).trans_lt (max_lt (mem_box.mp hp) (mem_box.mp hq)))

omit [Fintype K] in
lemma multiplicity (H : Place K h) (w : ℕ) {x y : K} (hy : y ≠ 0) (z : K) :
    #((box w).filter fun f => x+y*H.read f=z) ≤ 2^(w-h) := by
  let T := (box w).filter fun f => x+y*H.read f=z
  have ha : #(T ×ˢ box (min w h)) ≤ #(box w) := by
    refine card_le_card_of_injOn (fun a => a.1+a.2) ?_ ?_
    · rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      exact add_box (mem_filter.mp hp).1 (box_mono (min_le_left ..) hq)
    · rintro ⟨p,q⟩ ha ⟨r,s⟩ hb he
      obtain ⟨hp,hq⟩ := mem_product.mp ha
      obtain ⟨hr,hs⟩ := mem_product.mp hb
      have hh := mul_left_cancel₀ hy (add_left_cancel
        ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm))
      change p+q=r+s at he
      have hu := congrArg H.read he
      rw [map_add,map_add,hh] at hu
      have hv := H.short (box_mono (min_le_right ..) hq)
        (box_mono (min_le_right ..) hs) (add_left_cancel hu)
      change q=s at hv
      rw [hv] at he ⊢
      rw [add_right_cancel he]
  rw [card_product,card_box,card_box] at ha
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (min w h))
  rwa [← pow_add,show w-h+min w h=w by omega]

lemma flat_width (H : Place K h) (x y : K) (w : ℕ) (hq : Fintype.card K = 2^h) :
    flat H w x y = flat H (min w h) x y := by
  by_cases hv : w ≤ h
  · rw [min_eq_left hv]
  rw [min_eq_right (by omega)]
  have he : H.span h = univ := eq_univ_of_card _
    ((H.card_span le_rfl).trans hq.symm)
  have hh : H.span w = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z ∈ H.span h := he.symm ▸ mem_univ z
    exact image_mono H.read (box_mono (by omega : h ≤ w)) hz
  rw [flat,flat,he,hh]

lemma attenuate (H : Place K h) (w : ℕ) {x y : K} (hy : y ≠ 0)
    (hq : Fintype.card K = 2^h) (A : Finset K) :
    #((box w).filter fun f => x+y*H.read f ∈ A) ≤
      2^(w-h) * #(A ∩ flat H (min w h) x y) := by
  refine card_le_mul_card_image_of_maps_to (f:=fun f => x+y*H.read f) ?_ _ ?_
  · intro f hf
    obtain ⟨hf,hz⟩ := mem_filter.mp hf
    rw [← flat_width H x y w hq]
    exact mem_inter.mpr ⟨hz,(mem_flat H).mpr ⟨f,hf,rfl⟩⟩
  · intro z _
    refine le_trans (card_le_card ?_) (multiplicity H w (x:=x) hy z)
    intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩

def shade (d : Dial K (period h)) (S : WordSet I) (v : ℕ) (i : I) :=
  (film (period h) (span h v) (ink S h v i)).image (circle d)

lemma shade_bound (d : Dial K (period h)) (A : Finset K) (S : WordSet I)
    (v : ℕ) (i : I) :
    #(shade d S v i ∩ A) ≤
      #(film (period h) (span h v) (ink S h v i) ∩ orbit d A) := by
  refine le_trans (b:=#((film (period h) (span h v) (ink S h v i) ∩ orbit d A).image
    (circle d))) (card_le_card ?_) card_image_le
  intro z hz
  obtain ⟨hz,ha⟩ := mem_inter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,orbit_mem d ha⟩,rfl⟩

end Erdos749.Sound
