import Erdos749.NarrowsSites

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

def Short (l n : ℕ) := l ≤ n ∧ n-l ≤ 2^96 * pitch n
def Near (l n : ℕ) := edge n ≤ l ∧ l < n

lemma Short.half (h : Short l n) (hn : Mature n) : n ≤ 2*l := by
  have hh := hn.cove_wide
  have hu := hn.cove_le
  obtain ⟨hl,hh'⟩ := h
  norm_num at hh hh'
  omega

lemma Near.short (h : Near l n) : Short l n := by
  obtain ⟨hl,hh⟩ := h
  have ht := strip_small n
  rw [Timber.lag_eq] at ht
  exact ⟨hh.le,by norm_num at ht ⊢;omega⟩

lemma Near.crossing (h : Near l n) (hn : Mature n) (hl : Mature l) :
    cove n ≤ edge l := by
  have hh := h.short.half hn
  have he := hn.cove_bound
  have hv := hl.high
  rw [high_def] at hv
  norm_num at he
  omega

lemma Near.spot (h : Near l n) : edge l ≤ edge n ∧ edge n ≤ l :=
  ⟨edge_mono h.2.le,h.1⟩

lemma cross_cove (he : epoch l + 1 = epoch n) :
    prior n = cove l := by
  rw [prior,cove,← he,show epoch l+1-101=epoch l-100 by omega]

lemma cove_two (h : l ≤ n) (ht : n ≤ 2*l) (hn : Mature n) :
    cove n ≤ 2*cove l := by
  rcases earlier_epoch h ht with he|he
  · rw [cove,cove,he];omega
  rw [← cross_cove he,hn.prior_eq]

lemma same_batch (h : Short l n) (he : epoch l = epoch n)
    (hl : Mature l) (hn : Mature n) :
    batch l = batch n ∨ batch l + pitch l = batch n ∧ Post l ∧ Pre n := by
  have hp := same_pitch he
  have hu := hl.batch_low
  have hv := hn.batch_low
  have hd := batch_high l
  have hw := batch_high n
  have h0 := pitch_batch l
  rw [hp] at h0
  have h1 := pitch_batch n
  obtain ⟨hs,ht⟩ := h
  rw [hp,he] at hd
  rw [he] at hu
  norm_num at hu hv hd hw ht
  rcases lt_trichotomy (batch l) (batch n) with h2|h2|h2
  · have hh := divisor h0 h1 h2
    have hh' : batch l + pitch n = batch n := by
      by_contra h3
      have := divisor (dvd_add h0 dvd_rfl) h1 (lt_of_le_of_ne hh h3)
      omega
    right
    rw [hp]
    unfold Post Pre
    rw [hp,he]
    norm_num
    omega
  · exact Or.inl h2
  have := divisor h1 h0 h2
  omega

lemma old_last (h : Short l n) (he : epoch l + 1 = epoch n)
    (hl : Mature l) (hn : Mature n) :
    batch l+pitch l=cove l ∧ Post l ∧ batch n=0 ∧ Pre n := by
  have hp := pitch_ratio (h.half hn)
  have hc := hl.cove_eq
  have hd := batch_high l
  have hw := hn.batch_low
  have hh := hl.batch_end
  obtain ⟨hs,ht⟩ := h
  have hu := epoch_le hn.positive
  have he' : 2^epoch n = 2*2^epoch l := by rw [← he,pow_succ']
  norm_num at hd hc hw ht
  have h1 : batch l+pitch l=cove l := by
    by_contra hne
    have := divisor (dvd_add (pitch_batch l) dvd_rfl) hl.cove_dvd (lt_of_le_of_ne hh hne)
    omega
  have h2 : batch n = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (pitch_batch n)
    omega
  have := pitch_pos n
  unfold Post Pre
  norm_num
  omega

lemma pre_still (h : Pre n) : ¬Moving n := fun hh => hh.2.1 h
lemma post_still (h : Post n) : ¬Moving n := fun hh => hh.2.2 h

lemma sync_batch (h : Short l n) (he : epoch l = epoch n)
    (hb : batch l = batch n) :
    frontier l=frontier n ∨
    (frontier l=batch l ∧ frontier n=batch l+pitch l ∧
      (Moving l ∨ batch l < lo l)) := by
  have hp := same_pitch he
  obtain ⟨hs,ht⟩ := h
  have hpost : Post l → Post n := by unfold Post;rw [he,hp,hb];omega
  by_cases hl : Post l
  · exact Or.inl (by simp [frontier,hl,hpost hl,hb,hp])
  by_cases hn : Post n
  · right
    refine ⟨ite_eq_right hl,by rw [frontier,ite_eq_left hn,hp,hb],?_⟩
    rcases le_or_gt (lo l) (batch l) with hi|hi
    · refine Or.inl ⟨hi,?_,hl⟩
      unfold Pre
      rw [he,hp,hb]
      unfold Post at hn
      norm_num at ht hn ⊢
      omega
    exact Or.inr hi
  exact Or.inl (by simp [frontier,hl,hn,hb])

end Erdos749.Narrows
