import Erdos749.CubicError

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

def μ := coin.total
def v := powers coin 2
def w := powers coin 3

def diagPower (j n : ℕ) := center (fun i => (coin.prob n i)^j) n

lemma diag_error {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ((n:ℝ)+1)*|diagPower j n| ≤ 5000 := by
  unfold diagPower center
  split
  next hn =>
    have h : n-n/2 = n/2 := by omega
    change ((n:ℝ)+1)*|(p (n/2)*p (n-n/2))^j| ≤ _
    rw [h,← sq,abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    have hu := pow_le_one₀ (p_range (n/2)).1 (p_range (n/2)).2 (n := 2)
    have hv := pow_le_pow_of_le_one (sq_nonneg _) hu hj
    rw [pow_one] at hv
    have hc : (n:ℝ)+1 ≤ 2*(((n/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show n+1 ≤ 2*(n/2+1) by omega)
    have hp := P_le (n/2)
    unfold P at hp
    rw [abs_of_nonneg (sq_nonneg _)] at hp
    linarith only [mul_le_mul hc (hv.trans hp) (by positivity)
      (by positivity),b_upper (n/2)]
  · norm_num

lemma μ_id (n : ℕ) : (p ⋆₀ p) n = 2*μ n + diagPower 1 n := by
  simp only [via_range,μ,Coin.total,diagPower,pow_one]
  exact halve n (coin.prob n) (fun i hi => by
    rw [Coin.prob,Coin.prob,Nat.sub_sub_self hi,mul_comm])

lemma v_id (n : ℕ) : (P ⋆₀ P) n = 2*v n + diagPower 2 n := by
  simp only [via_range,v,powers,diagPower,P,← mul_pow]
  exact halve n (fun i => (coin.prob n i)^2) (fun i hi => by
    rw [Coin.prob,Coin.prob,Nat.sub_sub_self hi,mul_comm])

lemma μ_error {n : ℕ} (hn : 4 ≤ n) : ((n:ℝ)+1)*|(μ n-2)-3*J n| ≤ 3000 := by
  have he := μ_id n
  rw [profile_id,G_late hn] at he
  have hd : ((n:ℝ)+1)*|diff (G ⋆₀ G) n| ≤ 96 := by
    cases n with
    | zero => omega
    | succ i =>
      push_cast
      have h := abs_nonneg (diff (G ⋆₀ G) (i+1))
      nlinarith only [G_diff i,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h]
  have hu : 2*|(μ n-2)-3*J n| ≤ |diff (G ⋆₀ G) n|+|diagPower 1 n| := by
    rw [show 2*|(μ n-2)-3*J n| = |2*((μ n-2)-3*J n)| by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],show 2*((μ n-2)-3*J n) = diff (G ⋆₀ G) n - diagPower 1 n by
      linarith only [he]]
    exact abs_sub _ _
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)+1),
    hd,diag_error le_rfl n]

lemma v_error (n : ℕ) : ((n:ℝ)+1)*|v n-8*J n| ≤ 20000000 := by
  have he : 2*|v n-8*J n| ≤ |(P ⋆₀ P) n-16*J n|+|diagPower 2 n| := by
    rw [show 2*|v n-8*J n| = |2*(v n-8*J n)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
      show 2*(v n-8*J n) = (P ⋆₀ P) n-16*J n - diagPower 2 n by rw [v_id]; ring]
    exact abs_sub _ _
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1),
    square_error n,diag_error (show 1 ≤ 2 by decide) n]

lemma w_bound (n : ℕ) : 0 ≤ w n ∧ w n ≤ 50*central (n/2)*v n := by
  unfold w v powers
  constructor
  · exact sum_nonneg fun i _ =>
      pow_nonneg (mul_nonneg (coin.pos i) (coin.pos _)) _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [slots,mem_range] at hi
  rw [pow_succ',show coin.prob n i = p i*p (n-i) by rfl]
  exact mul_le_mul_of_nonneg_right
    (((mul_le_of_le_one_left (p_range (n-i)).1 (p_range i).2).trans (p_le _)).trans
      (mul_le_mul_of_nonneg_left (central_anti (by omega)) (by norm_num))) (sq_nonneg _)

end Erdos749.Moment.Cubic
