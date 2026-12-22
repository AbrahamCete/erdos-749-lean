import Erdos749.ScreeCrest

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

/-! Locate the first scale causing an actual halving of the
remaining origins. The threshold is stated on the original set. -/

def Falls (F : Finset ℕ) (v r : ℕ) := 2^(2*v+1) * labels F r ≤ F.card

lemma volume (F : Finset ℕ) (r : ℕ) :
    F.card ≤ 2^(2*r+1) * labels F r := by
  obtain ⟨p,Y,hp,hY,he⟩ := labels_spec F r
  let G (j : ℕ) := F.filter fun x => p x = j
  have hh (j) (hj : j ∈ F.image p) : (G j).card ≤ Y.card + 1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact hp.card x
  have hf : F.card = ∑ j ∈ F.image p, (G j).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem _ hi)
  refine hf.le.trans ((sum_le_card_nsmul _ _ _ hh).trans ?_)
  rw [smul_eq_mul,he,mul_comm (labels F r),pow_succ,pow_mul,show (2:ℕ)^2=4 from rfl]
  exact Nat.mul_le_mul_right _ (by have := (show 0 < 4^r by positivity);omega)

lemma Falls.start (hf : F.Nonempty) (h : Falls F v r) : v ≤ r := by
  have hh := Nat.le_of_mul_le_mul_right (h.trans (volume F r)) (labels_pos hf r)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

lemma Falls.advance (h : Falls F v r) (hg : G ⊆ F) (hn : G.Nonempty)
    (hu : F.card ≤ 2^(2*v)*G.card) :
    ∃ U, U ⊆ G ∧ U.Nonempty ∧ F.card ≤ 2^(2*(v+r+1))*U.card ∧
      2*height U ≤ height G := by
  obtain ⟨p,Y,hp,hY,he⟩ := labels_spec F r
  have hl : 2*(G.image p).card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*v) by positivity)
    rw [← mul_assoc,← pow_succ]
    have hh := (card_le_card (image_subset_image (f:=p) hg)).trans_eq he
    exact (Nat.mul_le_mul_left _ hh).trans (h.trans hu)
  obtain ⟨U,d,hu',_,hr,hs,_⟩ := chisel hn (hp.subset hg) hl
  refine ⟨U,hr.left,hu',?_,hr.height⟩
  refine hu.trans ((Nat.mul_le_mul_left _ (hs.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hY)))).trans_eq ?_)
  rw [show (4:ℕ)=2^2 from rfl,← pow_mul,← pow_add,← mul_assoc,← pow_add]
  ring_nf

end Erdos749.Spur
