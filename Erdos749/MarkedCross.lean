import Erdos749.MarkedEnergy

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A small exceptional set of heavy vertices can touch only a small
total pair mass. On odd targets each pair touches both parities. -/

variable {a : Coin} {H f : Seq} {K : ℝ} {S : Finset ℕ} {N n : ℕ}

lemma Spec.mass (s : Spec a H K) (x : ℕ) :
    budget a.p (4*x^2) ≤ K*x := by
  have hh := mass_bound a.pos s.cap (4*x^2)
  push_cast at hh
  have hk := s.size
  have hk' : 8*K ≤ K^2 := by nlinarith
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Nat.cast_nonneg x))
  unfold budget
  linarith only [hh,mul_le_mul_of_nonneg_right hk' (sq_nonneg (x:ℝ))]

lemma cross_budget (a : Coin) (hf : ∀ i, 0 ≤ f i) (hs : S ⊆ range N) :
    ∑ n ∈ S, (f ⋆₀ a.p) n ≤ budget f N * budget a.p N := by
  rw [budget,budget,Finset.sum_mul_sum,← sum_product']
  have hs' (n) (hn : n ∈ S) :
      (f ⋆₀ a.p) n = ∑ p ∈ (range N ×ˢ range N) with p.1+p.2=n, f p.1 * a.p p.2 := by
    have := mem_range.mp (hs hn)
    rw [conv]
    congr 1
    ext p
    simp only [mem_antidiagonal,mem_filter,mem_product,mem_range]
    omega
  rw [sum_congr rfl hs',← sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => p.1+p.2) (t := range (2*N))
    (by simp only [mem_product,mem_range]; omega)]
  exact sum_le_sum_of_subset_of_nonneg (hs.trans (range_mono (by omega)))
    fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (hf _) (a.pos _)

lemma cross_sum (a : Coin) (f : Seq) (hn : n%2 = 1) :
    (f ⋆₀ a.p) n =
      ∑ i ∈ slots n, (f i*a.p (n-i) + a.p i*f (n-i)) := by
  let z := fun i => f i*a.p (n-i) + a.p i*f (n-i)
  have he := halve n z (fun i hi => by
    simp only [z,Nat.sub_sub_self hi]
    ring)
  have hh : center z n = 0 := by simp [center,hn]
  rw [hh,add_zero] at he
  have hz : (∑ i ∈ range (n+1), z i) = (f ⋆₀ a.p) n + (f ⋆₀ a.p) n := by
    unfold z
    rw [sum_add_distrib,← via_range,← via_range,conv_comm a.p]
  rw [hz] at he
  change _ = ∑ i ∈ slots n, z i
  linarith only [he]

def part (a : Coin) (i j : ℕ) := if (i+j)%2 = 1 then a.p j else 0

lemma part_pos (a : Coin) (i j : ℕ) : 0 ≤ part a i j := by
  unfold part
  split
  · exact a.pos _
  · exact le_rfl

lemma odd_sum (a : Coin) (i : ℕ) (hn : n%2 = 1) :
    (part a i ⋆₀ a.p) n = a.total n := by
  rw [cross_sum _ _ hn,Coin.total]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (slot n j).mp hj
  unfold part Coin.prob
  split_ifs <;> first | omega | ring

lemma Spec.parity (s : Spec a H K) (i m : ℕ) :
    (m:ℝ) ≤ budget (part a i) (2*m) * budget a.p (2*m) + budget H (2*m) := by
  let T := (range m).image fun j => 2*j+1
  have ht : T ⊆ range (2*m) := by
    apply image_subset_iff.mpr
    simp only [mem_range]
    omega
  have he : T.card = m := (card_image_of_injective _ (fun j k h => by
    omega)).trans (card_range _)
  have hh : ∑ _ ∈ T, (1:ℝ) ≤ ∑ n ∈ T, ((part a i ⋆₀ a.p) n + H n) := by
    refine sum_le_sum fun n hn => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    rw [odd_sum a i (by omega)]
    exact s.odd _ (by omega)
  rw [sum_const,he,nsmul_eq_mul,mul_one,sum_add_distrib] at hh
  exact hh.trans (add_le_add (cross_budget _ (part_pos a i) ht)
    (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => s.pos _))

end Erdos749.Moment.Marked
