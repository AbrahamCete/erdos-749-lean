import Erdos749.TorrentPressure

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Offset histograms and their quadratic forms.  We do not assume that
offsets form an interval or a progression; their weights can vary.
-/

def weight (S : Finset ℕ) (f : ℕ → ℝ) (d : ℤ) :=
  ∑ p ∈ pairs S with gap p = d, f p.1 * f p.2

def norm (S : Finset ℕ) (f : ℕ → ℝ) := ∑ x ∈ S, f x ^ 2

def totalMass (S : Finset ℕ) (f : ℕ → ℝ) := (∑ x ∈ S, f x) ^ 2

lemma weighted (S : Finset ℕ) (f : ℕ → ℝ) (K : ℤ → ℝ) :
    ∑ d ∈ diffs S, weight S f d * K d =
      ∑ x ∈ S, ∑ y ∈ S, f x * f y * K (↑x-↑y) := by
  have hh (p) (hp : p ∈ pairs S) : gap p ∈ diffs S := mem_image_of_mem _ hp
  have he := sum_fiberwise_of_maps_to hh (fun p => f p.1 * f p.2 * K (gap p))
  conv_rhs at he => rw [pairs, sum_product]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun d _ => ?_
  rw [weight, Finset.sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

lemma weight_nn {f : ℕ → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) (d : ℤ) : 0 ≤ weight S f d := by
  refine sum_nonneg fun p hp => ?_
  have h := mem_product.mp (mem_filter.mp hp).1
  exact mul_nonneg (hf _ h.1) (hf _ h.2)

lemma weights (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ diffs S, weight S f d = totalMass S f := by
  simpa only [totalMass,sq,Finset.sum_mul_sum,mul_one] using weighted S f (fun _ => 1)

lemma weight_le (S : Finset ℕ) (f : ℕ → ℝ) (d : ℤ) : weight S f d ≤ norm S f := by
  let P := (pairs S).filter fun p => gap p = d
  have bound (g : Pair → ℕ) (hg : Set.MapsTo g ↑P ↑S) (hi : Set.InjOn g ↑P) :
      ∑ p ∈ P, f (g p) ^ 2 ≤ norm S f := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr (show ∀ p ∈ P, g p ∈ S from hg)) (fun i _ _ => sq_nonneg (f i)))
    rw [sum_image hi]
  have hl := bound Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (by
      intro p hp q hq he
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      unfold gap at *
      exact Prod.ext he (by omega))
  have hr := bound Prod.snd (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2)
    (by
      intro p hp q hq he
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      unfold gap at *
      exact Prod.ext (by omega) he)
  have he : 2 * weight S f d ≤ (∑ p ∈ P, f p.1 ^ 2) + ∑ p ∈ P, f p.2 ^ 2 := by
    rw [weight, Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by nlinarith only [sq_nonneg (f p.1 - f p.2)]
  linarith only [he,hl,hr]

lemma delta_le (F : Finset ℕ) (d : ℤ) : delta F d ≤ F.card := by
  simpa [weight,norm,delta,countAt] using weight_le F (fun _ => 1) d

lemma pressure_gram (hd : 0 ≤ δ) (h : Coverage δ A H N)
    (hs : S ⊆ range H) {f : ℕ → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) :
    pressure δ A H N / π * totalMass S f ≤ gram (box A N) S f := by
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos, mul_comm _ π]
  refine le_trans ?_ (order _ _ _)
  rw [totalMass, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_comm (pressure _ _ _ _)]
  refine mul_le_mul_of_nonneg_left ((press hd h).trans ?_) (mul_nonneg (hf _ hx) (hf _ hy))
  have hl : x+y ≤ 2*H := by
    have := mem_range.mp (hs hx)
    have := mem_range.mp (hs hy)
    omega
  exact sum_le_sum fun p _ => one_div_le_one_div_of_le (den_pos _)
    (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_right hl _)) _)

end Erdos749.Torrent
