import Erdos749.DeltaSlash

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Each translate of the line arm has a genuine nonzero
equation on each affine chart of the blocking arm. -/

variable (F : Frame p n) (W : Wheel p n)
variable {v : V (Sky p)} {w x y : Sky p}

def beam (w : Sky p) : V (Sky p) :=
  let u := orbit p n w
  let t := orbit p n u
  row F.a F.b F.c ((F.b-F.c)*u*t) ((F.c-F.a)*w*t) ((F.a-F.b)*w*u)

lemma beam_ne (hw : Live n w) (i : Bool) : slash (beam F w) p i ≠ 0 := by
  apply slash_ne ((show 2 ≤ 5 by decide).trans F.hp) i F.ab F.ca.symm
  have hu := (map_ne_zero (orbit p n)).mpr hw.2
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr F.cb.symm) hu)
    ((map_ne_zero (orbit p n)).mpr hu)

lemma along (hv : v.home n) (hx : x ∈ cell p n) (hy : y ∈ cell p n)
    (he : v.see F.a = w * (x+F.a*y)) : scalar (beam F w) v = 0 := by
  have hb : v.see F.b = orbit p n w * (x+F.b*y) := by
    rw [Frame.b,← hv.see,he,map_mul,map_add,map_mul,turn hx,turn hy]
  have hc : v.see F.c = orbit p n (orbit p n w) * (x+F.c*y) := by
    rw [Frame.c,← hv.see,hb,map_mul,map_add,map_mul,turn hx,turn hy]
  unfold beam
  rw [scalar_row,he,hb,hc]
  ring

lemma cross_beam {i : Bool} (hx : x ∈ cell p n) (hw : Live n w)
    (hy : W.name w - mark F W i x ∈ ruler F W) :
    x ∈ (slash (beam F w) p i).roots.toFinset := by
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots (beam_ne F hw i),Polynomial.IsRoot,slash_eval]
  obtain ⟨L,hL⟩ := (in_ruler F W).mp hy
  unfold Line.label mark at hL
  have hu := F.live_curve i hx
  have hl := L.live F
  have he : W.name ((curve p i x).see F.a) = W.name (w * L.val F) := by
    rw [W.product hw hl,← sub_neg_eq_add, hL,sub_sub_cancel]
  let s := (curve p i x).see F.a / (w*L.val F)
  have hs : s ∈ cell p n := (W.scalars hu (hw.mul hl)).mp he
  apply along F (curve_home i hx) ((cell p n).mul_mem hs L.hx) ((cell p n).mul_mem hs L.hy)
  rw [show w*(s*L.x+F.a*(s*L.y)) = s*(w*L.val F) by unfold Line.val; ring]
  exact (div_mul_cancel₀ _ (hw.mul hl).2).symm

lemma pierce (i : Bool) : Bound (piece F W i) (ruler F W) (deg p i) := by
  intro z
  obtain ⟨w,hw,rfl⟩ := W.surj z
  have hh : meet (piece F W i) (ruler F W) (W.name w) ⊆
      (slash (beam F w) p i).roots.toFinset.image (mark F W i) := by
    intro t ht
    obtain ⟨hl,hr⟩ := mem_meet.mp ht
    obtain ⟨x,hx,rfl⟩ := (mem_piece F W).mp hl
    exact mem_image.mpr ⟨x,cross_beam F W hx hw hr,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans
    (slash_small _ ((show 2 ≤ 5 by decide).trans F.hp) i).roots)

theorem screen_mixed : Bound (screen F W) (ruler F W) (p^2+p+1) := by
  rw [add_assoc]
  exact together (pierce F W true)
    (included (pierce F W false) (shadow_sub F W) (by exact fun _ h => h) le_rfl)

end Erdos749.Delta
