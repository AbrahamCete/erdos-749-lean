import Erdos749.TorrentOrder

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Transfer a prefix density hypothesis to the sum kernel, retaining the
factor two from strict pairs.  This part needs no cap, and controls finite
anchored tests directly.
-/

theorem two (A : Set ℕ) {n N : ℕ} (hn : n ≤ N) :
    2 * preCount (A+A) n ≤ preCount A N + ∑ s ∈ range n, (sumRep A s : ℝ) := by
  let D := (box A N).image (fun x => x+x)
  have he : 2 * preCount (A+A) n =
      ∑ s ∈ range n, if s ∈ A+A then (2:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hh : ∑ s ∈ range n, (if s ∈ D then (1:ℝ) else 0) ≤ preCount A N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((card_le_card (show (range n).filter (· ∈ D) ⊆ D from
      fun _ h => (mem_filter.mp h).2)).trans card_image_le)
  rw [he]
  refine le_trans ?_ (add_le_add_left hh _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  by_cases h : s ∈ A+A
  · rw [ite_eq_left h]
    have hp := sumRep_pos.mpr h
    split
    · exact_mod_cast (show 2 ≤ 1 + sumRep A s by omega)
    next hd =>
      obtain ⟨k,hk⟩ := even_away (A := A) (s := s) fun a ha he =>
        hd (mem_image.mpr ⟨a,mem_box.mpr
          ⟨by have := mem_range.mp hs; omega,ha⟩,he⟩)
      exact_mod_cast (show 2 ≤ 0 + sumRep A s by omega)
  · rw [ite_eq_right h]
    split <;> positivity

lemma partial_weights (f w : ℕ → ℝ) {a b : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : Antitone w) (h : ∀ n ≤ N, a * n ≤ b + ∑ i ∈ range n, f i) :
    a * (∑ i ∈ range N, w i) ≤ b * w 0 + ∑ i ∈ range N, f i * w i := by
  have hr (m : ℕ) (hl : m ≤ N) :
      a * (∑ i ∈ range m, w i) +
        (b + (∑ i ∈ range m, f i) - a * m) * w m ≤
      b * w 0 + ∑ i ∈ range m, f i * w i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hg := mul_le_mul_of_nonneg_left (hm (Nat.le_succ m)) (sub_nonneg.mpr (h _ hl))
      simp only [sum_range_succ, Nat.cast_succ] at hg ⊢
      linarith only [hg,ih (by omega)]
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (h _ le_rfl)) (hw N))).trans (hr _ le_rfl)

def span (H N : ℕ) := log (pt (2*H+N)) - log (pt (2*H)) - 1

lemma span_le (H N : ℕ) :
    span H N ≤ ∑ s ∈ range N, 1 / den (2*H+s) := by
  have h := harmonic_ge (2*H+N)
  rw [sum_range_add] at h
  unfold span
  linarith only [h,harmonic_le (2*H)]

def pressure (δ : ℝ) (A : Set ℕ) (H N : ℕ) :=
  2 * δ * span H N - (2 * δ * H + preCount A N) / den (2*H)

def Coverage (δ : ℝ) (A : Set ℕ) (H N : ℕ) :=
  ∀ n, H ≤ n → n ≤ N → δ * n ≤ preCount (A+A) n

theorem press (hd : 0 ≤ δ) (h : Coverage δ A H N) :
    pressure δ A H N ≤ hankel (box A N) (2*H) := by
  let w := fun i => 1 / den (2*H+i)
  have hw (i) : 0 ≤ w i := one_div_nonneg.mpr (den_pos _).le
  have hm : Antitone w := by
    intro i j hij
    exact one_div_le_one_div_of_le (den_pos _)
      (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_left hij _)) _)
  have hu (n) (hn : n ≤ N) :
      2 * δ * n ≤ 2 * δ * H + preCount A N + ∑ s ∈ range n, (sumRep A s : ℝ) := by
    rcases le_total H n with hl|hl
    · linarith only [two A hn,h _ hl hn,show 0 ≤ δ * H by positivity]
    · have hδ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl : (n:ℝ) ≤ H) hd
      linarith only [hδ,preCount_nn A N,sum_nonneg (s := range n)
        (fun s _ => Nat.cast_nonneg (α := ℝ) (sumRep A s))]
  have hh := partial_weights _ _ hw hm hu
  have he : pressure δ A H N ≤ ∑ s ∈ range N, (sumRep A s : ℝ) * w s := by
    have hs : span H N ≤ ∑ i ∈ range N, w i := span_le _ _
    have ht : (2 * δ * H + preCount A N) / den (2*H) =
        (2 * δ * H + preCount A N) * w 0 := by simp [w,div_eq_mul_inv]
    rw [pressure, ht]
    linarith only [hh,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*δ)]
  rw [hankel,sum_reps (box_range _ _) w]
  refine he.trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N ≤ 2*N))
    (fun s _ _ => mul_nonneg (Nat.cast_nonneg _) (hw s)))
  exact sum_le_sum fun s hs => le_of_eq (by rw [reps_eq _ (mem_range.mp hs)])

end Erdos749.Torrent
