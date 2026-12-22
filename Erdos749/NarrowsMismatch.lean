import Erdos749.NarrowsMatch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

/-- The spill caused by rebatching over several changes of mask. -/
def spill (l n : ℕ) :=
  if epoch l = epoch n then
    Ico (frontier l) (frontier n) ∪ Ico (frontier n) (frontier l)
  else
    range (frontier n) ∪ Ico (frontier l) (cove l)

lemma spill_ok (hl : Mature l) (_hn : Mature n) (h : l ≤ n) (ht : n ≤ 2*l)
    (hi : i ∉ spill l n) : grain l i = grain n i := by
  rcases earlier_epoch h ht with he|he
  · rw [spill,ite_eq_left he] at hi
    simp only [mem_union,mem_Ico] at hi
    have hh : i < frontier l ↔ i < frontier n := by omega
    simp only [grain,hh,newPitch,basePitch,cove,prior,he]
  rw [spill,ite_eq_right (by omega : epoch l ≠ epoch n)] at hi
  simp only [mem_union,mem_Ico,mem_range] at hi
  rw [grain_old (by omega : frontier n ≤ i),basePitch,cross_cove he]
  rcases lt_or_ge i (cove l) with ht|ht
  · rw [grain_new (by omega : i < frontier l),max_eq_left (pitch_mono ht.le)]
    rfl
  rw [immutable hl ht,max_eq_right (pitch_mono ht)]

lemma movement (h : Mature n) :
    2^epoch n + 2^100*frontier n ≤ n + 2^100*pitch n ∧
    n ≤ 2^epoch n + 2^100*frontier n + 2^100*pitch n := by
  have ha := batch_high n
  have hb := h.batch_low
  have := frontier_right n
  have := frontier_left n
  norm_num at ha hb ⊢
  omega

lemma spill_cost (hl : Mature l) (hn : Mature n) (h : l ≤ n) (ht : n ≤ 2*l) :
    2^100*(spill l n).card ≤ (n-l) + 2^101*pitch n := by
  obtain ⟨hl₁,hl₂⟩ := movement hl
  obtain ⟨hn₁,hn₂⟩ := movement hn
  have := pitch_mono h
  rcases earlier_epoch h ht with he|he
  · rw [spill,ite_eq_left he]
    have hu := card_union_le (Ico (frontier l) (frontier n)) (Ico (frontier n) (frontier l))
    rw [Nat.card_Ico,Nat.card_Ico] at hu
    norm_num at hl₁ hl₂ hn₁ hn₂ ⊢
    rw [he] at hl₁ hl₂
    omega
  rw [spill,ite_eq_right (by omega : epoch l ≠ epoch n)]
  have hu := card_union_le (range (frontier n)) (Ico (frontier l) (cove l))
  rw [Nat.card_Ico,card_range] at hu
  have hv := hl.cove_eq
  have := hl.frontier_end
  rw [← he,pow_succ'] at hn₁
  norm_num at hl₂ hn₁ hv ⊢
  omega

def waste (l n : ℕ) :=
  range (lo n) ∪ Ico (place n) (tip n) ∪ Ico (place l) (tip l) ∪ spill l n

lemma waste_ok (hl : Mature l) (hn : Mature n) (h : l ≤ n) (ht : n ≤ 2*l)
    (hu : i < cove n) (hi : i ∉ waste l n) : Match l n i := by
  simp only [waste,mem_union,mem_range,mem_Ico] at hi
  have := lo_mono h
  have he := hn.cove_bound
  have hg := hl.high
  rw [high_def] at hg
  have := hn.cove_edge
  norm_num at he
  exact ⟨by unfold Body;omega,by unfold Body;omega,spill_ok hl hn h ht (by tauto)⟩

def Long (l n : ℕ) := 2^96 * pitch n ≤ n-l

lemma Long.le (h : Long l n) : l ≤ n := by
  have := pitch_pos n
  unfold Long at h;norm_num at h;omega

lemma Long.waste (hd : Long l n) (hl : Mature l) (hn : Mature n) (ht : n ≤ 2*l) :
    2^88*(Narrows.waste l n).card ≤ n-l := by
  have hs := spill_cost hl hn hd.le ht
  have hh : (Narrows.waste l n).card ≤ lo n + span n + span l + (spill l n).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)) _)
    · rw [card_range,Nat.card_Ico,tip,Nat.add_sub_cancel_left]
    rw [Nat.card_Ico,tip,Nat.add_sub_cancel_left]
  have := span_le n
  have := span_le l
  have := pitch_mono hd.le
  unfold lo at hh
  unfold Long at hd
  norm_num at hd hs ⊢
  omega

end Erdos749.Narrows
