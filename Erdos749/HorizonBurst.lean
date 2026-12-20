import Erdos749.HorizonRow
import Erdos749.HorizonAbundance

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}


def burst (a : Coin) (i q m : ℕ) : M := ∑ X ∈ family i q m, wick a X

def wave (a : Coin) (i q k : ℕ) : M := ∑ t ∈ range k, burst a i q (64^t)

def energy (a : Coin) (i q k : ℕ) :=
  ∑ t ∈ range k, weightSum a (family i q (64^t))

lemma burst_sq (h : Upper a B) (hr : 12 ≤ R) (hi : i < q)
    (hn : 41*(q*m) ≤ N) :
    Mosaic.E a R (range N) (burst a i q m * burst a i q m) ≤
      price B ^ 7 * weightSum a (family i q m) := by
  rw [burst,sum_mul]
  simp only [weightSum,mul_sum,map_sum]
  refine sum_le_sum fun X hx => ?_
  apply le_trans _ (h.row_bound hr hi hn hx)
  exact sum_le_sum fun Y _ => le_abs_self _

lemma burst_cross (a : Coin) (hr : 12 ≤ R) (hi : i < q) (hx : anchor i q ⊆ range N)
    (hn : 41*(q*m) ≤ N) :
    Mosaic.E a R (range N) (wick a (anchor i q) * burst a i q m) =
      -(wt a (anchor i q) * weightSum a (family i q m))/2 := by
  simp only [burst,weightSum,mul_sum,map_sum,← sum_neg_distrib,sum_div]
  exact sum_congr rfl fun Y hy => entry a hr hi hx hn hy

lemma burst_zero (a : Coin) (hr : 12 ≤ R) (hi : i < q)
    (hn : 41*(q*64^t) ≤ N) (hs : s < t) :
    Mosaic.E a R (range N) (burst a i q (64^s) * burst a i q (64^t)) = 0 := by
  have hp : q ≤ q*64^s := Nat.le_mul_of_pos_right _ (by positivity)
  have he : q*(64^s)*64 ≤ q*64^t := by
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) hs)
  unfold burst
  rw [sum_mul]
  simp only [mul_sum,map_sum]
  refine sum_eq_zero fun X hx => sum_eq_zero fun Y hy =>
    orthogonal a hr (at_scale hi (by omega : 41*(q*64^s) ≤ N) hx)
      (at_scale hi hn hy) (induced hi hy) (fun j hj => ?_)
  have := (induced hi hx).zone hj
  omega

lemma earlier (hn : 41*(q*64^k) ≤ N) (ht : t ∈ range k) : 41*(q*64^t) ≤ N := by
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (mem_range.mp ht).le))) hn

lemma wave_sq (h : Upper a B) (hr : 12 ≤ R) (hi : i < q)
    (hn : 41*(q*64^k) ≤ N) :
    Mosaic.E a R (range N) (wave a i q k * wave a i q k) ≤ price B ^ 7 * energy a i q k := by
  rw [wave,sum_mul]
  simp only [energy,mul_sum,map_sum]
  refine sum_le_sum fun t ht => ?_
  rw [sum_eq_single_of_mem t ht]
  · exact burst_sq h hr hi (earlier hn ht)
  intro j hj hjt
  rcases Nat.lt_or_gt_of_ne hjt with h'|h'
  · rw [mul_comm]
    exact burst_zero a hr hi (earlier hn ht) h'
  exact burst_zero a hr hi (earlier hn hj) h'

lemma wave_cross (a : Coin) (hr : 12 ≤ R) (hi : i < q) (hx : anchor i q ⊆ range N)
    (hn : 41*(q*64^k) ≤ N) :
    Mosaic.E a R (range N) (wick a (anchor i q) * wave a i q k) =
      -(wt a (anchor i q) * energy a i q k)/2 := by
  simp only [wave,energy,mul_sum,map_sum,← sum_neg_distrib,sum_div]
  exact sum_congr rfl fun t ht => burst_cross a hr hi hx (earlier hn ht)

end Erdos749.Moment.Horizon
