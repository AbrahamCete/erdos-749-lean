import Erdos749.TorrentTrim

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Independent angular aperture 2⁻ⁱ and depth of repetition t.
The witnesses, including every repeated side, are all in [n/W,n].
-/

def interior (A : Set ℕ) (W n : ℕ) := {a | a ∈ A ∧ n ≤ W*a}

def cone (A : Set ℕ) (W i : ℕ) (t : ℝ) : Set ℕ :=
  {n | ∃ p ∈ fibers (interior A W n) n, ∃ q ∈ fibers (interior A W n) n,
    p ≠ q ∧ p ≠ q.swap ∧
    2^i * (↑p.1 - ↑q.1 : ℤ).natAbs < n ∧
    t < delta (box (interior A W n) (n+1)) (↑p.1 - ↑q.1)}

lemma cone_sub {γ t : ℝ} (ht : γ * i ≤ t) (A : Set ℕ) (W : ℕ) :
    cone A W i t ⊆ packed A γ i := by
  rintro n ⟨p,hp,q,hq,h₁,h₂,hl,hr⟩
  have hm (r : Pair) (hr : r ∈ fibers (interior A W n) n) : r ∈ fibers A n := by
    obtain ⟨he,hx,hy⟩ := mem_fibers.mp hr
    exact mem_fibers.mpr ⟨he,hx.1,hy.1⟩
  refine ⟨p,hm p hp,q,hm q hq,h₁,h₂,hl,lt_of_le_of_lt ht (hr.trans_le (delta_mono ?_ _))⟩
  intro a ha
  obtain ⟨hx,hy⟩ := mem_box.mp ha
  exact mem_box.mpr ⟨hx,hy.1⟩

lemma into_cone {k : ℝ} (hK : K = 2^i * H) (hw : 2*N ≤ W*K) :
    crowd (box (suffix A K) N) (range H) k ⊆ box (cone A W i (k/2)) (2*N) := by
  intro n hn
  have hn' := mem_range.mp (support_range (box_range _ _) (mem_filter.mp hn).1)
  obtain ⟨p,hp,q,hq,h₁,h₂,hd,hδ⟩ := (mem_filter.mp hn).2
  have sub (a : ℕ) (ha : a ∈ box (suffix A K) N) : a ∈ interior A W n := by
    have hh := (mem_box.mp ha).2
    exact ⟨hh.1,hn'.le.trans (hw.trans (Nat.mul_le_mul_left _ hh.2))⟩
  have hm (r : Pair) (hr : r ∈ solutions (box (suffix A K) N) (box (suffix A K) N) n) :
      r ∈ fibers (interior A W n) n := by
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hr
    exact mem_fibers.mpr ⟨he,sub _ hx,sub _ hy⟩
  refine mem_box.mpr ⟨hn',p,hm p hp,q,hm q hq,h₁,h₂,?_,hδ.trans_le (delta_mono ?_ _)⟩
  · have hh := (mem_box.mp (mem_solutions.mp hp).1.1).2.2
    have := (mem_solutions.mp hp).2
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (width_lt (mem_filter.mp hd).1) (by positivity)) (by omega)
  · intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_box.mpr ⟨by omega,sub _ hx⟩

variable {α : ℝ}

lemma cone_bill (hH : 0 < H) (hL : 1 ≤ L) (hu : 0 < u)
    (hl : u*2^i*L ≤ H) (hd : 0 ≤ δ) (hc : GlobalCap A B)
    (hh : Coverage δ (suffix A (2^i*H)) (u*(2^i*H)) (u*(2^i*H)*L))
    (hk : 1 ≤ α * log (L:ℝ))
    (hs : √(2*B) + 1 ≤ η * log (L:ℝ))
    (hg : 2*η*log (L:ℝ) ≤
      (2*δ*log (L:ℝ) - fee δ B) / π - α * log (L:ℝ)) :
    (η * log (L:ℝ))^2 * H ≤ 4 * B^2 *
      preCount (cone A (2*u*L) i (α * log (L:ℝ) / 2)) (2*u*L*2^i*H) := by
  let K := 2^i*H
  let N := u*K*L
  let G := suffix A K
  have hK : H ≤ u*K :=
    (Nat.le_mul_of_pos_left H (by positivity : 0 < 2^i)).trans (Nat.le_mul_of_pos_left K hu)
  have he : √(2*B) ≤ η * log (L:ℝ) := by linarith only [hs]
  have hN : √(N:ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact_mod_cast (show N ≤ H^2 from
      (show N = u*2^i*L*H by unfold N K; ring).trans_le
        ((Nat.mul_le_mul_right _ hl).trans_eq (sq H).symm))
  have hG := suffix_cap hc K
  have hj : L ≤ u*K :=
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < u*2^i)).trans hl).trans hK
  have hm := (root_count hG N).trans
    (mul_le_mul he hN (sqrt_nonneg _) ((sqrt_nonneg _).trans he))
  have hb : (α*log (L:ℝ) + 2*(η*log (L:ℝ))) * π ≤ pressure δ G (u*K) N := by
    refine le_trans ?_ (rate hd (hH.trans_le hK) hL hj hG)
    rw [← le_div_iff₀ pi_pos]
    linarith only [hg]
  have hr := clashes hd hh (range_mono hK) hk (hG.box N)
    ((sqrt_nonneg _).trans he) hb (by rw [card_range]; exact hm)
  rw [card_range] at hr
  rw [show 2*u*L*2^i*H=2*N by unfold N K; ring]
  exact hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (into_cone (W := 2*u*L) (hK := rfl)
      (by change 2*N ≤ 2*u*L*K; unfold N; exact le_of_eq (by ring))))) (by positivity))

end Erdos749.Torrent
