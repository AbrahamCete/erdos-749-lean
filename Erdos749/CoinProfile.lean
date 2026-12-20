import Erdos749.CoinPairs

/-!
The sequence c(n) = binom(2n,n)/4^n has convolution identically one.
The proof below uses only its first-order recurrence, including at 0.
-/

open Filter Finset Real
open scoped Topology
noncomputable section
namespace Erdos749.Moment

def central : ℕ → ℝ
  | 0 => 1
  | i+1 => (i+(1/2:ℝ)) * central i / (i+1)

lemma central_pos (i) : 0 < central i := by
  induction i with
  | zero => norm_num [central]
  | succ i ih => rw [central]; positivity

lemma central_step (i : ℕ) :
    ((i:ℝ)+1) * central (i+1) = ((i:ℝ)+1/2)*central i := by
  rw [central]
  field_simp

lemma central_anti : Antitone central := by
  refine antitone_nat_of_succ_le fun i => ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
  rw [central_step]
  linarith [central_pos i]

lemma central_le (i) : central i ≤ 1 :=
  (central_anti (Nat.zero_le i)).trans_eq (by rfl)

lemma central_sq (i : ℕ) : ((i:ℝ)+1)*central i ^ 2 ≤ 1 := by
  induction i with
  | zero => norm_num [central]
  | succ i ih =>
    rw [central]
    push_cast
    field_simp
    have hu : ((i:ℝ)+1+1)*(i+1/2:ℝ)^2 ≤ (i+1:ℝ)*((i:ℝ)+1)^2 := by
      linarith [Nat.cast_nonneg (α := ℝ) i]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (central i)),
      mul_le_mul_of_nonneg_right ih (sq_nonneg ((i:ℝ)+1))]

lemma central_zero : Tendsto central atTop (𝓝 0) := by
  have ht := tendsto_atTop_add_const_right atTop (1:ℝ)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun n => √(central n ^ 2)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => central n^2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
        (fun _ => sq_nonneg _) fun n => by
          rw [le_div_iff₀ (by positivity)]
          simpa [mul_comm] using central_sq n
    simpa using hb.sqrt
  simpa only [sqrt_sq (central_pos _).le] using hs

def raw (n i : ℕ) := central i * central (n-i)

lemma raw_symm {n i : ℕ} (h : i ≤ n) : raw n (n-i) = raw n i := by
  simp [raw, Nat.sub_sub_self h, mul_comm]

lemma twice_first (n : ℕ) :
    2 * ∑ i ∈ range (n+1), (i:ℝ) * raw n i = n * ∑ i ∈ range (n+1), raw n i := by
  let f := fun i : ℕ => (i:ℝ) * raw n i
  have h := sum_range_reflect f (n+1)
  simp only [Nat.add_sub_cancel] at h
  change 2 * ∑ i ∈ range (n+1), f i = _
  rw [two_mul]
  conv_lhs => rhs; rw [← h]
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold f
  rw [raw_symm hi', Nat.cast_sub hi']
  ring

theorem raw_sum (n : ℕ) : ∑ i ∈ range (n+1), raw n i = 1 := by
  induction n with
  | zero => simp [raw, central]
  | succ n ih =>
    have h := twice_first (n+1)
    rw [sum_range_succ' (fun i => (i:ℝ)*raw (n+1) i)] at h
    have he : ∑ i ∈ range (n+1), ((i+1:ℕ):ℝ)*raw (n+1) (i+1) =
        ∑ i ∈ range (n+1), ((i:ℝ)*raw n i + (1/2)*raw n i) := by
      refine sum_congr rfl fun i _ => ?_
      unfold raw
      rw [Nat.add_sub_add_right, Nat.cast_add_one, ← mul_assoc, central_step]; ring
    rw [he, sum_add_distrib, ← Finset.mul_sum (a := (1/2:ℝ)), ih, Nat.cast_zero, Nat.cast_add_one] at h
    have h' := twice_first n
    rw [ih] at h'
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    linarith only [h,h']

def center (f : ℕ → ℝ) (n : ℕ) := if n%2 = 0 then f (n/2) else 0

lemma halve (n : ℕ) (f : ℕ → ℝ) (h : ∀ i ≤ n, f (n-i) = f i) :
    ∑ i ∈ range (n+1), f i = 2 * ∑ i ∈ slots n, f i + center f n := by
  let g := fun i => if i < (n+1)/2 then f i else 0
  let u := fun i => if n/2 = i then center f n else 0
  have hg : ∑ i ∈ range (n+1), g i = ∑ i ∈ slots n, f i := by
    unfold g
    rw [← sum_filter]
    congr 1
    ext a
    simp [slots]
    omega
  have hu : ∑ i ∈ range (n+1), u i = center f n :=
    sum_ite_eq_of_mem (range (n+1)) (n/2) (fun _ => center f n) (mem_range.mpr (by omega))
  have hr := sum_range_reflect g (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [two_mul, ← hg, ← hu]
  conv_rhs => lhs; rhs; rw [← hr]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold g u center
  rw [h i hi']
  split_ifs <;> grind

end Erdos749.Moment
