import Erdos749.SevenDebtPin

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! A rare forced coordinate tests the *other* endpoint in its
slot. The price is relative to the larger marginal, not the product. -/

variable {a : Coin} {n N i : ℕ} {v : Weights}

def live (a : Coin) (n) := (slots n).filter fun i => 0 < a.prob n i

lemma two_others (hl : Small a n) (ht : 1 ≤ a.total n) (hi : i ∈ slots n) :
    ∃ j ∈ live a n, j ≠ i ∧ ∃ k ∈ live a n, k ≠ i ∧ k ≠ j := by
  let S := (slots n).erase i
  have he : a.prob n i + ∑ j ∈ S, a.prob n j = a.total n :=
    add_sum_erase (slots n) (a.prob n) hi
  obtain ⟨j,hj,hp⟩ := (sum_pos_iff_of_nonneg (s := S) (fun j _ => a.prob_pos n j)).mp
    (by linarith only [he,ht,hl i hi])
  obtain ⟨hj',hjs⟩ := mem_erase.mp hj
  have hf := add_sum_erase S (a.prob n) hj
  obtain ⟨k,hk,hq⟩ := (sum_pos_iff_of_nonneg (s := S.erase j) (fun k _ => a.prob_pos n k)).mp
    (by linarith only [he,hf,ht,hl i hi,hl j hjs])
  obtain ⟨hk',hks⟩ := mem_erase.mp hk
  obtain ⟨hki,hks'⟩ := mem_erase.mp hks
  exact ⟨j,mem_filter.mpr ⟨hjs,hp⟩,hj',k,mem_filter.mpr ⟨hks',hq⟩,hki,hk'⟩

lemma Seven.bump (h : Seven a n N v) (hl : Small a n) (ht : 1 ≤ a.total n)
    (hi : i ∈ live a n) {z : ℝ} (hz : ∀ j ∈ live a n, high a n j ≤ z) :
    high a n i ≤ 4 * project n N v ∅ + 3*z/1000 := by
  obtain ⟨his,hp⟩ := mem_filter.mp hi
  have hpi : 0 < a.p (pick a n i) := by
    refine lt_of_le_of_ne (a.pos _) ?_
    rintro hh
    rw [score,← hh,zero_mul] at hp
    exact (lt_irrefl _ hp)
  have hc := (h.pin (side_sub _ h.length (mem_image_of_mem _ his)) hpi).project
  obtain ⟨j,hj,hji,k,hk,hki,hkj⟩ := two_others hl ht his
  obtain ⟨hjs,hpj⟩ := mem_filter.mp hj
  obtain ⟨hks,hpk⟩ := mem_filter.mp hk
  have he := pin_else a his hjs hji
  have hf := pin_else a his hks hki
  have hb := marked_bound hc hjs hks hkj.symm (he.symm ▸ hpj) (hf.symm ▸ hpk)
  rw [he,hf,pin_total _ his] at hb
  have hh (t) (hst : t ∈ live a n) : a.prob n t ≤ z/1000 := by
    rw [score,div_eq_mul_one_div,mul_comm z]
    exact mul_le_mul (hl.picked (mem_filter.mp hst).1) (hz _ hst)
      ((a.pos _).trans (le_max_left _ _)) (by norm_num)
  linarith only [hb,h.toVertices.project.tight hl.light,hh i hi,hh j hj,hh k hk]

theorem Seven.peak (h : Seven a n N v) (hl : Small a n) (hi : i ∈ live a n) :
    high a n i ≤ 5 * project n N v ∅ := by
  have hs := h.toVertices.project
  by_cases ht : 1 ≤ a.total n
  · obtain ⟨j,hj,hm⟩ := exists_max_image (live a n) (high a n) ⟨i,hi⟩
    linarith only [h.bump hl ht hj hm,hm i hi,hs.empty.1]
  linarith only [ht,hs.tight hl.light,high_bound a n i]

lemma Seven.squares (h : Seven a n N v) (hl : Small a n) :
    powers a 2 n ≤ project n N v ∅ := by
  have hm := h.toVertices.project
  calc
    _ ≤ project n N v ∅/4 * a.total n := by
      rw [Coin.total,Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (a.prob_pos _ _)
      by_cases hp : 0 < a.prob n i
      · have hb := h.peak hl (mem_filter.mpr ⟨hi,hp⟩)
        rw [score]
        linarith only [mul_le_mul (hl.picked hi) hb
          ((a.pos i).trans (le_max_left _ _)) (by norm_num),hm.empty.1]
      linarith only [hp,hm.empty.1]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm.total.2 hm.empty.1]

end Erdos749.Moment.SevenDebt
