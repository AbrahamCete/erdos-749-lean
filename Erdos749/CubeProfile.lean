import Erdos749.CubeTop

/-! A single product profile works at every target, including n = 0. -/

open Finset Real
noncomputable section
namespace Erdos749.Moment

def floorSize (d : ℕ) := 8*(d+2)+1

def envelope (M : ℕ) : Coin where
  p i := min 1 (√((M:ℝ)/(i+1)))
  pos _ := le_min (by norm_num) (sqrt_nonneg _)
  bound _ := min_le_left _ _

lemma envelope_one {M i : ℕ} (h : i < M) : (envelope M).p i = 1 := by
  apply min_eq_left
  rw [Real.le_sqrt' (by norm_num),le_div_iff₀ (by positivity)]
  simpa using (show (i:ℝ)+1 ≤ M by exact_mod_cast h)

lemma envelope_third {M i : ℕ} (h : 9*M ≤ i) : (envelope M).p i ≤ 1/3 := by
  apply le_trans (min_le_right _ _)
  rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  constructor
  · norm_num
  · linarith [show (9:ℝ)*M ≤ i from by exact_mod_cast h]

lemma envelope_quarter {M i : ℕ} (h : 16*M ≤ i) : (envelope M).p i ≤ 1/4 := by
  apply le_trans (min_le_right _ _)
  rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  constructor
  · norm_num
  · linarith [show (16:ℝ)*M ≤ i from by exact_mod_cast h]

lemma central_lower (i : ℕ) : 1 ≤ (4*(i:ℝ)+1)*central i ^ 2 := by
  induction i with
  | zero => norm_num [central]
  | succ i ih =>
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((i:ℝ)+1)^2)
    have he := congrArg (fun x : ℝ => x^2) (central_step i)
    simp only [mul_pow] at he
    linarith only [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ ((i:ℝ)+1)^2),
      congrArg (fun z => (4*((i:ℝ)+1)+1)*z) he,sq_nonneg (central i)]

lemma envelope_upper (M i : ℕ) : (envelope M).p i ≤ 2*√M*central i := by
  apply le_trans (min_le_right _ _)
  rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  have hp := central_pos i
  constructor
  · positivity
  · rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (central_lower i) (Nat.cast_nonneg (α := ℝ) M),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg (central i))]

lemma upper_total (M n : ℕ) : (envelope M).total n ≤ 2*M := by
  have he : (envelope M).total n ≤ 4*M * ∑ i ∈ slots n, raw n i := by
    rw [Coin.total,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hp := (envelope M).pos i
    apply le_trans (mul_le_mul (envelope_upper M i) (envelope_upper M (n-i))
      ((envelope M).pos _) (hp.trans (envelope_upper _ _)))
    rw [raw]
    have hm := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)
    exact le_of_eq (by linear_combination 4 * central i * central (n-i) * hm)
  have hh := halve n (raw n) (fun _ hi => raw_symm hi)
  rw [raw_sum] at hh
  have hc : 0 ≤ center (raw n) n := by
    unfold center raw; split; exact mul_nonneg (central_pos _).le (central_pos _).le; exact le_rfl
  linarith only [he,congrArg (fun x => (M:ℝ)*x) hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hc]

lemma envelope_lower {M n i : ℕ} (h : M ≤ n) (hi : i ≤ n) :
    √((M:ℝ)/(n+1)) ≤ (envelope M).p i := by
  apply le_min
  · rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
    constructor; norm_num
    linarith [show (M:ℝ) ≤ n from by exact_mod_cast h]
  · apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

lemma lower_total (d n : ℕ) (h : floorSize d ≤ n) :
    4*((d:ℝ)+2) ≤ (envelope (floorSize d)).total n := by
  let M := floorSize d
  have he : ∑ _i ∈ slots n, ((M:ℝ)/(n+1)) ≤ (envelope M).total n := by
    apply sum_le_sum
    intro i hi
    have hl := (slot _ _).mp hi
    calc
      _ = √((M:ℝ)/(n+1)) * √((M:ℝ)/(n+1)) := by rw [Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul (envelope_lower h (by omega : i ≤ n))
        (envelope_lower h (Nat.sub_le n i)) (sqrt_nonneg _) ((envelope M).pos _)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at he
  apply le_trans _ he
  rw [le_div_iff₀ (by positivity)]
  have hb : (n:ℝ) ≤ 2*(slots n).card := by
    exact_mod_cast (show n ≤ 2*(slots n).card by rw [slots,card_range]; omega)
  have hh : (8:ℝ)*(d+2)+1 ≤ n := by unfold floorSize at h; exact_mod_cast h
  have hm : (M:ℝ) = 8*(d+2)+1 := by simp [M,floorSize]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) M),
    congrArg (fun z => (n:ℝ)*z) hm,hh]

end Erdos749.Moment
