import Erdos749.TorrentClash

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Angular targets with a non-local condition: the displacement must occur
often in the set *by the time the target is reached*. It is not enough
to postulate a list of split angles at the target.
-/

def packed (A : Set ℕ) (γ : ℝ) (i : ℕ) : Set ℕ :=
  {n | ∃ p ∈ fibers A n, ∃ q ∈ fibers A n,
    p ≠ q ∧ p ≠ q.swap ∧
    2^i * (↑p.1 - ↑q.1 : ℤ).natAbs < n ∧
    γ * i < delta (box A (n+1)) (↑p.1-↑q.1)}

def charge (A : Set ℕ) (γ : ℝ) (i : ℕ) :=
  (2:ℝ)^(i+1) * (packed A γ i).upperDensity

variable {α γ : ℝ}

lemma width_lt {d : ℤ} (h : d ∈ diffs (range H)) : d.natAbs < H := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have := mem_range.mp hx
  have := mem_range.mp hy
  unfold gap
  omega

lemma packed_of_crowd (ha : 0 ≤ α) (hi : i ≤ j) (hn : 2^i * H ≤ n)
    (ht : n ∈ crowd (box A N) (range H) (α * log (↑(2^j:ℕ):ℝ))) :
    n ∈ packed A (α * log 2 / 2) i := by
  obtain ⟨p,hp,q,hq,h₁,h₂,hd,hδ⟩ := (mem_filter.mp ht).2
  have hm (r : Pair) (hr : r ∈ solutions (box A N) (box A N) n) :
      r ∈ fibers A n := by
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hr
    exact mem_fibers.mpr ⟨he,(mem_box.mp hx).2,(mem_box.mp hy).2⟩
  refine ⟨p,hm p hp,q,hm q hq,h₁,h₂,?_,?_⟩
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (width_lt (mem_filter.mp hd).1) (by positivity)) hn
  · refine lt_of_le_of_lt ?_ (hδ.trans_le (delta_mono (G := box A (n+1)) ?_ _))
    · push_cast
      rw [Real.log_pow]
      have ht := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi : (i:ℝ) ≤ j) (mul_nonneg ha (log_pos (by norm_num : (1:ℝ)<2)).le)
      linarith only [ht]
    · intro a hh
      obtain ⟨ha',hl⟩ := mem_filter.mp hh
      exact mem_box.mpr ⟨by omega,(mem_box.mp ha').2⟩

lemma band (hH : 0 < H) (h₁ : H ≤ n) (h₂ : n < 2^(j+1)*H) :
    ∃ i ∈ range (j+1), 2^i*H ≤ n ∧ n < 2^(i+1)*H := by
  obtain ⟨i,hi,hx⟩ := exists_nat_pow_near
    (show 1 ≤ n/H by exact (Nat.le_div_iff_mul_le hH).mpr (by simpa using h₁))
    (by decide : 1 < 2)
  have he := (Nat.div_lt_iff_lt_mul hH).mpr h₂
  exact ⟨i,mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hi.trans_lt he)),
    (Nat.le_div_iff_mul_le hH).mp hi,(Nat.div_lt_iff_lt_mul hH).mp hx⟩

lemma route (hH : 0 < H) (ha : 0 ≤ α) (A : Set ℕ) (j : ℕ) :
    (crowd (box A (H*2^j)) (range H) (α * log (↑(2^j:ℕ):ℝ))).card ≤
    H + ∑ i ∈ range (j+1), (box (packed A (α * log 2 / 2) i) (2^(i+1)*H)).card := by
  let V := fun i => box (packed A (α * log 2 / 2) i) (2^(i+1)*H)
  refine le_trans ?_ (Nat.add_le_add_left (card_biUnion_le (s := range (j+1)) (t := V)) H)
  refine le_trans ?_ ((card_union_le (range H) ((range (j+1)).biUnion V)).trans_eq (by rw [card_range]))
  apply card_le_card
  intro n hn
  rcases lt_or_ge n H with h|h
  · exact mem_union_left _ (mem_range.mpr h)
  have hh : n < 2^(j+1)*H := by
    rw [show 2^(j+1)*H=2*(H*2^j) by ring]
    exact mem_range.mp (support_range (box_range _ _) (mem_filter.mp hn).1)
  obtain ⟨i,hi,hl,hu⟩ := band hH h hh
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,
    mem_box.mpr ⟨hu,packed_of_crowd ha (Nat.lt_succ_iff.mp (mem_range.mp hi)) hl hn⟩⟩)

end Erdos749.Torrent
