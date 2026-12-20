import Erdos749.CoinProfile

/-! A true product law has asymptotically Poisson factorial moments
on every large sum fibre, uniformly in how far the draw is continued. -/

open Filter Finset Real
open scoped Topology
noncomputable section
namespace Erdos749.Moment

lemma raw_bound {n i : ℕ} (hi : n/2 ≤ n-i) : raw n i ≤ central (n/2) := by
  apply (mul_le_of_le_one_left (central_pos _).le (central_le i)).trans
  exact central_anti hi

lemma raw_half (n : ℕ) :
    1/2 - central (n/2) ≤ ∑ i ∈ slots n, raw n i ∧
    ∑ i ∈ slots n, raw n i ≤ 1/2 := by
  have he := halve n (raw n) fun i hi => raw_symm hi
  rw [raw_sum] at he
  have h : 0 ≤ center (raw n) n ∧ center (raw n) n ≤ central (n/2) := by
    unfold center
    split
    · exact ⟨mul_nonneg (central_pos _).le (central_pos _).le,raw_bound (by omega)⟩
    · exact ⟨le_rfl,(central_pos _).le⟩
  constructor <;> linarith

def profile (u : ℝ) : Coin where
  p i := min 1 (√(2*u) * central i)
  pos i := le_min (by norm_num) (mul_nonneg (sqrt_nonneg _) (central_pos _).le)
  bound i := min_le_left _ _

lemma profile_le {u : ℝ} (hu : 0 ≤ u) (n i : ℕ) :
    (profile u).prob n i ≤ 2*u*raw n i := by
  apply (mul_le_mul (min_le_right _ _) (min_le_right _ _) ((profile u).pos _)
    (mul_nonneg (sqrt_nonneg _) (central_pos i).le)).trans
  rw [mul_mul_mul_comm, ← sq, sq_sqrt (by positivity)]
  exact le_rfl

lemma profile_small {u : ℝ} (hu : 0 ≤ u) (n i : ℕ) (hi : i ∈ slots n) :
    (profile u).prob n i ≤ 2*u*central (n/2) := by
  rw [slots, mem_range] at hi
  exact (profile_le hu _ _).trans (mul_le_mul_of_nonneg_left (raw_bound (by omega)) (by positivity))

lemma profile_sandwich {u : ℝ} (hu : 0 ≤ u) {s : ℕ}
    (hs : ∀ i ≥ s, √(2*u)*central i ≤ 1) (n : ℕ) :
    u - (s+1:ℝ)*(2*u*central (n/2)) ≤ (profile u).total n ∧ (profile u).total n ≤ u := by
  let M := 2*u*central (n/2)
  have hM : 0 ≤ M := mul_nonneg (by positivity) (central_pos _).le
  have he : ∑ i ∈ slots n, (2*u*raw n i - (profile u).prob n i) ≤ s*M := by
    have hh : ∑ i ∈ slots n, (2*u*raw n i - (profile u).prob n i) ≤
        ∑ i ∈ slots n, if i ∈ range s then M else 0 := by
      refine sum_le_sum fun i hi => ?_
      split
      · exact (sub_le_self _ (mul_nonneg ((profile u).pos _) ((profile u).pos _))).trans
          (mul_le_mul_of_nonneg_left (raw_bound (by rw [slots,mem_range] at hi; omega))
            (by positivity))
      · rename_i h
        rw [slots,mem_range] at hi
        have h₁ := hs i (by rw [mem_range] at h; omega)
        have h₂ := hs (n-i) (by rw [mem_range] at h; omega)
        simp only [Coin.prob, profile, min_eq_right h₁, min_eq_right h₂]
        rw [mul_mul_mul_comm (√(2*u)) _ (√(2*u)), ← sq, sq_sqrt (by positivity), raw, sub_self]
    rw [sum_ite_mem _ _ (fun _ => M),sum_const,nsmul_eq_mul] at hh
    have hc : (slots n ∩ range s).card ≤ s :=
      (card_le_card inter_subset_right).trans_eq (card_range _)
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM)
  rw [sum_sub_distrib, ← Finset.mul_sum] at he
  have h₁ := mul_le_mul_of_nonneg_left (raw_half n).1 (by positivity : 0 ≤ 2*u)
  have h₂ := mul_le_mul_of_nonneg_left (raw_half n).2 (by positivity : 0 ≤ 2*u)
  have h₃ := sum_le_sum (s := slots n) (fun i _ => profile_le hu n i)
  rw [← Finset.mul_sum] at h₃
  unfold Coin.total
  unfold M at he
  constructor <;> linarith

lemma central_half_zero : Tendsto (fun n : ℕ => central (n/2)) atTop (𝓝 0) := by
  refine central_zero.comp (tendsto_atTop.mpr ?_ : Tendsto (fun n : ℕ => n/2) atTop atTop)
  intro k
  filter_upwards [eventually_ge_atTop (2*k)] with n hn
  omega

lemma total_limit {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (profile u).total atTop (𝓝 u) := by
  have he : Tendsto (fun i => √(2*u)*central i) atTop (𝓝 0) := by
    simpa using central_zero.const_mul (√(2*u))
  obtain ⟨s,hs⟩ := eventually_atTop.mp (he.eventually_le_const (by norm_num : (0:ℝ) < 1))
  have hl : Tendsto (fun n : ℕ => u - (s+1:ℝ)*(2*u*central (n/2))) atTop (𝓝 u) := by
    simpa using ((central_half_zero.const_mul (2*u)).const_mul (s+1:ℝ)).const_sub u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (profile_sandwich hu hs n).1) (fun n => (profile_sandwich hu hs n).2)

theorem factorial_limit {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    Tendsto (fun n => (profile u).fac (range (n+1)) j n) atTop (𝓝 (u^j)) := by
  induction j with
  | zero => simp [Coin.fac, fall, Coin.const]
  | succ j ih =>
    have h := fun n => (profile u).fac_sandwich (n := n) (S := range (n+1))
      (Subset.refl _) j (profile_small hu n)
    have hl := ((total_limit hu).sub ((central_half_zero.const_mul (2*u)).const_mul (j:ℝ))).mul ih
    rw [pow_succ']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ ((total_limit hu).mul ih)
      (fun n => (h n).1) (fun n => (h n).2)
    simpa only [mul_zero, sub_zero] using hl

end Erdos749.Moment
