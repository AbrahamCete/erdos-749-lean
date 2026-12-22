import Erdos749.ShoalTone
import Erdos749.ShoalRoll

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Roll (n : ℕ) := (i : ↥(inside n)) → ↥(guide n i.val)

/-- Keep the (large, dependent) product out of reductions of index types. -/
lemma copy_number (n : ℕ) : ∃ k : ℕ, Fintype.card (Roll n) = k := ⟨_,rfl⟩

def copies (n : ℕ) := (copy_number n).choose

lemma copies_eq (n : ℕ) : Fintype.card (Roll n) = copies n := (copy_number n).choose_spec

def pages (n : ℕ) : Roll n ≃ Fin (copies n) := Fintype.equivFinOfCardEq (copies_eq n)

abbrev Mark (n : ℕ) := Tags (copies n)

lemma copies_pos (n : ℕ) : 0 < copies n := by
  rw [← copies_eq]
  apply Fintype.card_pos_iff.mpr
  exact ⟨fun i => Classical.choice (guide_exists n i.val).to_subtype⟩

lemma copies_le (h : Mature n) : copies n ≤ purse n := by
  rw [← copies_eq]
  unfold Roll
  rw [Fintype.card_pi]
  apply le_trans (b:=∏ _i : ↥(inside n), 2^feeBits)
  · apply Finset.prod_le_prod
    intro i _
    rw [Fintype.card_coe,guide_eq h i.property]
    exact ((shelf i.val (opened h i.property)).ways _).trans cost
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul,mul_comm feeBits]
  exact Nat.pow_le_pow_right (by decide) (pay h)

lemma copies_few (h : Mature n) : copies n ≤ purse n^3 :=
  (copies_le h).trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n) (by decide)))

lemma copies_n (h : Mature n) : copies n ≤ n :=
  (copies_le h).trans (((pow_one _).symm.le.trans
    (Nat.pow_le_pow_right (purse_pos n) (by decide))).trans h.saved)

def ribbon (n : ℕ) (u : Mark n) : Stripe :=
  fun i => if hi : i ∈ inside n then
    ((pages n).symm u.2 ⟨i,hi⟩).val else ∅

lemma ribbon_mem (u : Mark n) (hi : i ∈ inside n) : ribbon n u i ∈ guide n i := by
  rw [ribbon,dite_eq_left hi]
  exact ((pages n).symm u.2 ⟨i,hi⟩).property

lemma ribbon_size (h : Mature n) (u : Mark n) (i : ℕ) : (ribbon n u i).card ≤ 2^span i := by
  by_cases hi : i ∈ inside n
  · have hh := ribbon_mem u hi
    rw [guide_eq h hi] at hh
    exact (shelf i (opened h hi)).small _ _ hh
  simp only [ribbon,dite_eq_right hi,card_empty,Nat.zero_le]

lemma ribbon_exists (S : Stripe) (hs : ∀ i ∈ inside n, S i ∈ guide n i) :
    ∃ u : Mark n, ∀ i ∈ inside n, ribbon n u i = S i := by
  let v : Roll n := fun i => ⟨S i.val,hs i.val i.property⟩
  refine ⟨(false,pages n v),fun i hi => ?_⟩
  simp only [ribbon,dite_eq_left hi,Equiv.symm_apply_apply,v]

variable {U : Mark n} {V : Mark l}

def sheet (n : ℕ) (u : Mark n) := panel (ribbon n u) (lane n).a (lane n).b

lemma sheet_cap (h : Mature n) (g : Mature l) (u : Mark n) (v : Mark l)
    (ha : Edge a) (hb : Edge b) (hu : a ≤ b)
    (hi : poles a b ⊆ inside n) (hj : poles a b ⊆ inside l) :
    Bound (panel (ribbon n u) a b) (panel (ribbon l v) a b) (clash n l) := by
  intro z
  apply (panel_cap _ _ (fun _ => if tone n = tone l then 2 else 1) ha hb hu
    (fun _ hw => guide_cap h g (hi hw) (hj hw) (ribbon_mem u (hi hw)) (ribbon_mem v (hj hw))) _).trans
  unfold clash
  split
  · rw [prod_const]
    exact (Nat.pow_le_pow_right (by decide) (card_le_card hi)).trans (clash_price h)
  simp

lemma self_cap (h : Mature n) (u v : Mark n) : Bound (sheet n u) (sheet n v) (purse n) :=
  fun _ => (sheet_cap h h u v (low_edge n) (high_edge n) (lane n).left
    (Subset.refl _) (Subset.refl _) _).trans (clash_small n _)

lemma segment (h : Mature n) (u : Mark n) (ha : Edge a) (hb : Edge b) (hu : a ≤ b) :
    (panel (ribbon n u) a b).card ≤ 2^(b-a) := by
  rw [panel_size _ ha hb hu, ← panel_scale ha hb hu]
  exact prod_le_prod fun i _ => ribbon_size h u i

lemma partial_size (h : Mature n) (u : Mark n) (ha : Edge a) (hu : a ≤ l) :
    (panel (ribbon n u) a l).card ≤ 2^(l-a+pitch l) := by
  have he : a ≤ wall (slot l) := ha.ge.trans (wall_mono.monotone (slot_mono hu))
  have hl := wall_le l
  rw [Shoal.split _ ha (wall_edge _) he hl,tensor_size (by omega),
    blank _ (slot_wall _),card_univ,word_card]
  refine (Nat.mul_le_mul_right _ (segment h u ha (wall_edge _) he)).trans ?_
  rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := border l;omega)

lemma ribbon_open (h : Mature n) (u : Mark n) (hi : i ∈ inside n) :
    Aperture (ribbon n u i) := by
  have hh := ribbon_mem u hi
  rw [guide_eq h hi] at hh
  exact (shelf i (opened h hi)).aperture _ _ hh

end Erdos749.Shoal
