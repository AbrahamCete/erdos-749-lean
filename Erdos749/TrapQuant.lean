import Erdos749.TrapTiles

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {L : ℕ}

/-!
A quantitative, fixed-cap, frozen-prefix obstruction. There is no
upper or self-representation assumption on the responding set.
-/

def push (D : Set ℕ) (L : ℕ) :=
  ∀ (B : Set ℕ) (u : ℕ), floorSize L < (window B u (width L)).card →
    ∃ n : ℕ, u+2^L ≤ n ∧ n < u+reach L ∧ L+1 < mixed D B n

lemma push.mono (h : push D L) (hd : D ⊆ A) : push A L := by
  intro B u hh
  obtain ⟨n,h₁,h₂,h₃⟩ := h B u hh
  refine ⟨n,h₁,h₂,h₃.trans_le ?_⟩
  refine ways_mono ?_ Subset.rfl _
  intro x hx
  exact mem_box.mpr ⟨(mem_box.mp hx).1,hd (mem_box.mp hx).2⟩

lemma mixed_at (ht : ∀ x ∈ T, u+x ∈ B) (hd : ∀ x ∈ T, x ≤ n ∧ n-x ∈ D) :
    T.card ≤ mixed D B (u+n) := by
  refine card_le_card_of_injOn (fun x => (n-x,u+x)) ?_ ?_
  · intro x hx
    obtain ⟨hl,hm⟩ := hd _ hx
    exact mem_solutions.mpr ⟨⟨mem_box.mpr ⟨by dsimp; omega,hm⟩,
      mem_box.mpr ⟨by dsimp; omega,ht _ hx⟩⟩,by dsimp; omega⟩
  · intro x _ y _ he
    exact Nat.add_left_cancel (congrArg Prod.snd he)

lemma shelf_push (hl : 0 < L) (F : Finset ℕ) : push (shelf F L) L := by
  intro B u hh
  let V := (window B u (width L)).image (fun x => x-u)
  have he : V.card = (window B u (width L)).card := by
    refine card_image_of_injOn ?_
    intro x hx y hy he
    have := (mem_window.mp hx).1
    have := (mem_window.mp hy).1
    dsimp at he
    omega
  have hv : V ⊆ range (width L) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := mem_window.mp ha; omega)
  obtain ⟨T,ht,hu⟩ := inevitable hv (hh.trans_eq he.symm)
  let Y : Item L := ⟨T,ht⟩
  have ha (x) (hx : x ∈ Y.val) : u+x ∈ B := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu hx)
    obtain ⟨h₁,_,h₂⟩ := mem_window.mp ha
    rwa [Nat.add_sub_of_le h₁]
  have hb (x) (hx : x ∈ Y.val) : x ≤ target Y ∧ target Y-x ∈ (shelf F L : Set ℕ) :=
    ⟨Y.small hx,shelf_item F Y x hx⟩
  have hx : 2^L ≤ target Y := (wide_enough L).trans (Nat.le_add_left _ _)
  have hy : target Y < reach L := start_small hl _
  exact ⟨u+target Y,by omega,by omega,(show L+1 < Y.val.card by rw [Y.spec.2.1]; omega).trans_le
    (mixed_at ha hb)⟩

theorem frozen (hl : 0 < L) (hf : F ⊆ range (2^L)) (hc : 4 ≤ c)
    (hd : ∀ n, ways F F n ≤ c) :
    ∃ G : Finset ℕ, G ⊆ range (2^(1024*L^2)) ∧ G ∩ range (2^L) = F ∧
      (∀ n, ways G G n ≤ c) ∧ ∀ (B : Set ℕ) (u : ℕ),
      2^(11*L) < (window B u (2^(65*L))).card →
      ∃ n : ℕ, u+2^L ≤ n ∧ n < u+2^(1024*L^2) ∧ L+1 < mixed G B n :=
  ⟨shelf F L,shelf_range hl hf,shelf_freeze hf,shelf_cap hf hc hd,shelf_push hl F⟩

theorem fast_threshold (c : ℕ) (hl : 0 < L) :
    (∃ D : Set ℕ, (∀ n, sumRep D n ≤ c) ∧ push D L) ↔ 4 ≤ c := by
  constructor
  · rintro ⟨D,h₁,h₂⟩
    by_contra! h
    obtain ⟨B,hb,_,hc⟩ := below_four (D := D) (fun n => (h₁ n).trans (by omega))
    have ht : 64*(2^(12*L))^4 ≤ width L := by
      rw [← pow_mul,show 64 = (2:ℕ)^6 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega : 6+12*L*4 ≤ 65*L)
    have hu : box B (64*(2^(12*L))^4) ⊆ window B 0 (width L) := by
      rw [window_zero]
      exact fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1.trans_le ht,(mem_box.mp hx).2⟩
    have hm : floorSize L < 2^(12*L) :=
      Nat.pow_lt_pow_right (by decide) (by omega : 11*L < 12*L)
    obtain ⟨n,_,_,hn⟩ := h₂ B 0 (hm.trans_le ((hc _).trans (card_le_card hu)))
    exact hn.not_ge ((hb n).trans (by omega))
  · intro h
    have hh := shelf_cap (L := L) (empty_subset _) h (by simp [ways,solutions])
    exact ⟨shelf ∅ L,fun n => by rw [← self]; exact finite_compatible hh n,shelf_push hl _⟩

end Erdos749.Trap
