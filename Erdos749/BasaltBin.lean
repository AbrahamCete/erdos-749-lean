import Erdos749.BasaltChisel

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {p : ℕ → ℕ}

lemma Stencil.card (h : Stencil F p S) (x : ℕ) :
    (row F p x).card ≤ S.card+1 := by
  by_cases hn : (row F p x).Nonempty
  · let z := (row F p x).min' hn
    have hz : z ∈ row F p x := min'_mem ..
    refine le_trans (b := (insert 0 S).card) ?_ (card_insert_le ..)
    apply card_le_card_of_injOn (fun y => y-z)
    · intro y hy
      rcases (min'_le _ y hy).eq_or_lt with he|hl
      · change z = y at he
        change y-z ∈ insert 0 S
        rw [← he,Nat.sub_self]; exact mem_insert_self ..
      · exact mem_insert_of_mem (h z (row_mem.mp hz).1 y
          (row_mem.mp hy).1 hl ((row_mem.mp hz).2.trans (row_mem.mp hy).2.symm))
    · intro y hy u hu he
      have ha : z ≤ y := min'_le _ _ hy
      have hb : z ≤ u := min'_le _ _ hu
      change y-z = u-z at he
      omega
  · rw [not_nonempty_iff_eq_empty.mp hn];simp

def score (F : Finset ℕ) (p : ℕ → ℕ) (x : ℕ) := Nat.log 2 (row F p x).card

lemma score_le (h : Stencil F p S) (hk : S.card ≤ 2^k) (hk' : 0 < k) (x : ℕ) :
    score F p x ≤ k := by
  have he : (row F p x).card < 2^(k+1) := by
    have ht := h.card x
    have hp : 1 < 2^k := one_lt_pow₀ (by decide) hk'.ne'
    rw [pow_succ];omega
  by_cases hn : (row F p x).card = 0
  · simp [score,hn]
  · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hn he)

lemma bins (h : Stencil F p S) (hw : 0 < w) (hu : w ≤ 4) (hs : S.card ≤ 2^(w*2^a))
    (hf : G ⊆ F) (hg : G.Nonempty) :
    ∃ j ≤ w*2^a, ∃ U, U ⊆ G ∧ U.Nonempty ∧ G.card ≤ 2^(a+3)*U.card ∧
      (∀ x ∈ U, score F p x = j) ∧ (U.image p).card * 2^j ≤ F.card := by
  let R (j : ℕ) := G.filter fun x => score F p x = j
  let I := range (w*2^a+1)
  obtain ⟨j,hj,hJ⟩ := exists_max_image I (fun j => (R j).card) (by unfold I;simp)
  have he : G ⊆ I.biUnion R := fun x hx => mem_biUnion.mpr
    ⟨score F p x,mem_range.mpr (Nat.lt_succ_of_le (score_le h hs (by positivity) x)),
      mem_filter.mpr ⟨hx,rfl⟩⟩
  have hh : G.card ≤ 2^(a+3)*(R j).card := by
    apply ((card_le_card he).trans (card_biUnion_le_card_mul _ _ _ hJ)).trans
    apply Nat.mul_le_mul_right
    unfold I
    rw [card_range,pow_add]
    have := Nat.mul_le_mul_right (2^a) hu
    have : 0 < 2^a := by positivity
    omega
  have hn : (R j).Nonempty := card_pos.mp
    (Nat.pos_of_dvd_of_pos (dvd_mul_left ..) ((card_pos.mpr hg).trans_le hh))
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),R j,filter_subset ..,hn,hh,
    fun x hx => (mem_filter.mp hx).2,?_⟩
  rw [← smul_eq_mul,← sum_const]
  refine le_trans ?_ ((sum_card_fiberwise_eq_card_filter F ((R j).image p) p).le.trans
    (card_filter_le ..))
  apply sum_le_sum
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [← show score F p x = j from (mem_filter.mp hx).2]
  exact Nat.pow_log_le_self _ (card_pos.mpr ⟨x,row_self (hf (mem_filter.mp hx).1)⟩).ne'

end Erdos749.Basalt
