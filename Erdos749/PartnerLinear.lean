import Erdos749.PartnerLocal

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

lemma close_count (hd : economy D 0 d) (hf : (F : Set ℕ) ⊆ D)
    (hu : ∀ x ∈ F, ∀ y ∈ F, x < y+2*L^2) :
    F.card ≤ (d+2)*L := by
  by_cases h : L = 0
  · have hh : F = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx => by have := hu x hx x hx; simp [h] at this
    simp [hh]
  let T := (F ×ˢ F) \ F.diag
  have ht : T.card ≤ d*(2*L^2) := by
    refine le_trans (hd (2*L^2) T ?_) (by simp)
    intro v hv
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp hl
    exact ⟨hf ha,hf hb,fun he => hh (mem_diag.mpr ⟨ha,he⟩),hu _ ha _ hb,hu _ hb _ ha⟩
  have hp : F.card^2 ≤ d*(2*L^2)+F.card := by
    have hh := card_sdiff_add_card_inter (F ×ˢ F) F.diag
    have he := (card_le_card (inter_subset_right (s₁ := F ×ˢ F) (s₂ := F.diag))).trans_eq
      (diag_card F)
    rw [sq,← card_product,← hh]
    exact Nat.add_le_add ht he
  by_contra! hh
  have he' := Nat.mul_le_mul_left ((d+2)*L) hh.le
  have ht' := Nat.mul_le_mul_left F.card hh
  rw [Nat.succ_eq_add_one] at ht'
  have he'' := Nat.mul_le_mul_left (L^2) (show 2*d+1 ≤ (d+2)^2 by nlinarith)
  nlinarith only [hp,he'',he',ht',show 0 < L by omega]

theorem of_linear (hd : economy D 0 d) : sparse D (d+2) := by
  constructor
  · intro L
    refine close_count hd (fun _ hx => (mem_box.mp hx).2) ?_
    exact fun x hx y _ => (mem_box.mp hx).1.trans_le (Nat.le_add_left _ _)
  · intro n L
    obtain ⟨hs,he,_⟩ := slice_data D n (2*L^2)
    rw [← he]
    refine close_count hd hs ?_
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := mem_range.mp (mem_filter.mp hb).1
    omega

end Erdos749.Trap.Partner
