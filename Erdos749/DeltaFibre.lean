import Erdos749.DeltaCut

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The inverse calculation bounds all four ordered products of
the two charts, before the blocking set is even thinned. -/

variable {G : Type} [AddCommGroup G]
variable {A B D E : Finset G}

lemma swap (h : Bound A B k) : Bound B A k := by
  intro t
  refine le_trans ?_ (h t)
  apply card_le_card_of_injOn (fun x => t-x)
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_meet.mp hx
    exact mem_meet.mpr ⟨hr,by simpa only [sub_sub_cancel] using hl⟩
  exact fun _ _ _ _ he => sub_right_inj.mp he

lemma together [DecidableEq G] (h : Bound A D n) (h' : Bound B D m) : Bound (A ∪ B) D (n+m) := by
  intro t
  refine le_trans (card_le_card ?_) ((card_union_le ..).trans (Nat.add_le_add (h t) (h' t)))
  intro x hx
  obtain ⟨hu,hh⟩ := mem_meet.mp hx
  exact (mem_union.mp hu).elim (fun ha => mem_union_left _ (mem_meet.mpr ⟨ha,hh⟩))
    (fun hb => mem_union_right _ (mem_meet.mpr ⟨hb,hh⟩))

lemma included (h : Bound A B n) (hD : D ⊆ A) (hE : E ⊆ B) (hn : n ≤ m) :
    Bound D E m := by
  intro t
  refine le_trans (card_le_card ?_) ((h t).trans hn)
  intro x hx
  obtain ⟨hd,he⟩ := mem_meet.mp hx
  exact mem_meet.mpr ⟨hD hd,hE he⟩

lemma both [DecidableEq G] (h₁ : Bound A D k) (h₂ : Bound A E k) (h₃ : Bound B D k) (h₄ : Bound B E k) :
    Bound (A ∪ B) (D ∪ E) (4*k) := by
  rw [show 4*k = (k+k)+(k+k) by omega]
  exact together (swap (together (swap h₁) (swap h₂))) (swap (together (swap h₃) (swap h₄)))

variable (F : Frame p n) (W : Wheel p n)
variable {u v : V (Sky p)} {w x : Sky p} {a : Circle p n}

lemma product_test (hu : u.home n) (hv : v.home n)
    (hu' : u.nonzero) (hv' : v.nonzero) (hw : Live n w)
    (he : W.name (u.see F.a) + W.name (v.see F.a) = W.name w)
    (i : Bool) (ht : test p i v = 0) : test p i (F.inverse w u) = 0 := by
  have hx := F.live hu hu'
  have hy := F.live hv hv'
  rw [← W.product hx hy] at he
  let c := w/(u.see F.a * v.see F.a)
  have hc : c ∈ cell p n := (W.scalars hw (hx.mul hy)).mp he.symm
  have hh : w = u.see F.a * (v.times c).see F.a := by
    rw [see_scale,mul_left_comm,div_mul_cancel₀ _ (hx.mul hy).2]
  apply F.inverse_test hu (hv.scale hc) hh
  rw [scale_test (Fact.out : p.Prime).pos,ht,mul_zero]

def mark (i : Bool) (x : Sky p) := W.name ((curve p i x).see F.a)
def piece (i : Bool) := (pond p W.hn).image (mark F W i)

lemma mem_piece {i : Bool} :
    a ∈ piece F W i ↔ ∃ x ∈ cell p n, mark F W i x = a := by
  simp [piece]

lemma c_nz (i : Bool) (x : Sky p) : (curve p i x).nonzero :=
  (curve_pos (Fact.out : p.Prime).pos i x).imp_right Or.inr

lemma product_cut {i j : Bool} {x y : Sky p}
    (hx : x ∈ cell p n) (hy : y ∈ cell p n) (hw : Live n w)
    (he : mark F W j x + mark F W i y = W.name w) :
    x ∈ (F.cut w i j).roots.toFinset := by
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots (F.cut_ne hw.2 i j),Polynomial.IsRoot,F.cut_eval]
  exact product_test F W (curve_home j hx) (curve_home i hy)
    (c_nz j x) (c_nz i y) hw he i (test_curve (Fact.out : p.Prime).pos i y)

theorem pieces (i j : Bool) : Bound (piece F W j) (piece F W i) (2*p^4) := by
  intro z
  obtain ⟨w,hw,rfl⟩ := W.surj z
  have hh : meet (piece F W j) (piece F W i) (W.name w) ⊆
      (F.cut w i j).roots.toFinset.image (mark F W j) := by
    intro t ht
    obtain ⟨hl,hr⟩ := mem_meet.mp ht
    obtain ⟨x,hx,rfl⟩ := (mem_piece F W).mp hl
    obtain ⟨y,hy,he⟩ := (mem_piece F W).mp hr
    exact mem_image.mpr ⟨x,product_cut F W hx hy hw
      (by rw [he,add_sub_cancel]),rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (F.cut_degree w i j).roots)

end Erdos749.Delta
