import Erdos749.MarkedTaper
import Erdos749.MarkedBounds

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

variable {r : ℝ} {M L : ℕ}

lemma en_mono {L M : ℕ} (h : L ≤ M) (f : Seq) : en L f ≤ en M f :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _

lemma squares_weighted (a : Coin) (r : ℝ) (hm : L ≤ M) :
    ∑ n ∈ range L, (r^n)^2 * powers a 2 n ≤ (en M (taper r L a.p))^2 := by
  let f := taper r L a.p
  let u := fun i => (f i)^2
  refine le_trans ?_ ((first_mass (f := u) (fun _ => sq_nonneg _) L).trans
    (pow_le_pow_left₀ (en_nonneg L f) (en_mono hm f) 2))
  refine sum_le_sum fun n hn => ?_
  rw [powers,Finset.mul_sum,via_range]
  have hs : slots n ⊆ range (n+1) := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun i => u i * u (n-i))
    fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have hi' := mem_range.mp (hs hi)
  have hn' := mem_range.mp hn
  simp only [u,f,taper,ite_eq_left (show i < L by omega),
    ite_eq_left (show n-i < L by omega),Coin.prob]
  have he : r^n = r^i * r^(n-i) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [he]
  ring

lemma mid_weighted (a : Coin) (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : L ≤ M) :
    ∑ n ∈ range L, (r^n)^2 * (midProb a n)^2 ≤ en M (taper r L a.p) := by
  rw [← sum_filter_of_ne (p := fun n => n%2 = 0)
    (by intro n _ hn; by_contra he; simp [midProb,he] at hn)]
  refine sum_le_sum_of_injOn (· / 2) ?_ ?_ ?_ (fun _ _ _ => sq_nonneg _)
  · intro i hi j hj he
    dsimp at he
    simp only [mem_coe,mem_filter,mem_range] at hi hj
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (by omega)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    rw [midProb,ite_eq_left he,taper,ite_eq_left (show i/2 < L by omega),mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hr hr' (by omega)) 2)
      (sq_nonneg _)

def refSeq (i : ℕ) := 2*central i

lemma ref_pos (n) : 0 ≤ refSeq n := mul_nonneg (by norm_num) (central_pos _).le

lemma ref_conv (n) : (refSeq ⋆₀ refSeq) n = 4 := by
  calc
    _ = 4*(central ⋆₀ central) n := by
      rw [via_range,via_range,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by unfold refSeq; ring
    _ = 4 := by rw [cc]; norm_num

lemma ref_en (m : ℕ) (h : M ≤ 2^m) :
    en M refSeq ≤ 4*((m:ℝ)+1) := by
  have he : en M refSeq = 4*en M central := by
    rw [en,en,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by unfold refSeq; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left ((en_mono h _).trans (central_energy m)) (by norm_num)

end Erdos749.Moment.Marked
