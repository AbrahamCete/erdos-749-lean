import Erdos749.CubicLimit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! The inverse factorial-moment matrix at support {1,2,3,4}.
The two boundary weights enter the simplex at speed 2J. -/

def ρ₂ (n) := (moment coin 3 n-5*moment coin 2 n+12*moment coin 1 n-12)/2
def ρ₃ (n) := (-moment coin 3 n+4*moment coin 2 n-8*moment coin 1 n+8)/2
def ρ₄ (n) := moment coin 3 n/24-ρ₃ n/4
def ρ₁ (n) := 1-ρ₂ n-ρ₃ n-ρ₄ n

lemma two_scaled : Tendsto (fun n => ρ₂ n/J n) atTop (𝓝 2) := by
  have he := (((δ_scaled.mul (((δ_zero.pow 2).add δ_zero).add_const 4)).sub
    (v_scaled.mul ((δ_zero.const_mul 3).add_const 1))).add
      (w_scaled.const_mul 2)).div_const 2
  norm_num at he
  refine he.congr (fun n => ?_)
  simp only [ρ₂,moment_one,moment_two,moment_three,δ,μ,v,w]
  ring

lemma three_scaled : Tendsto (fun n => ρ₃ n/J n) atTop (𝓝 2) := by
  have he := (((v_scaled.mul ((δ_zero.const_mul 3).add_const 2)).sub
    (δ_scaled.mul (((δ_zero.pow 2).add (δ_zero.const_mul 2)).add_const 4))).sub
      (w_scaled.const_mul 2)).div_const 2
  norm_num at he
  refine he.congr (fun n => ?_)
  simp only [ρ₃,moment_one,moment_two,moment_three,δ,μ,v,w]
  ring

lemma four_limit : Tendsto ρ₄ atTop (𝓝 (1/3)) := by
  have he := (three_limit.div_const 24).sub ((unscale three_scaled).div_const 4)
  norm_num at he
  exact he

lemma one_limit : Tendsto ρ₁ atTop (𝓝 (2/3)) := by
  have he := (((unscale two_scaled).const_sub 1).sub (unscale three_scaled)).sub four_limit
  norm_num at he
  exact he

lemma positive : ∀ᶠ n in atTop, 0 < ρ₁ n ∧ 0 < ρ₂ n ∧ 0 < ρ₃ n ∧ 0 < ρ₄ n := by
  filter_upwards [J_pos,one_limit.eventually_const_lt (by norm_num : (0:ℝ) < 2/3),
    two_scaled.eventually_const_lt (by norm_num : (0:ℝ) < 2),
    three_scaled.eventually_const_lt (by norm_num : (0:ℝ) < 2),
    four_limit.eventually_const_lt (by norm_num : (0:ℝ) < 1/3)]
    with n hn h₁ h₂ h₃ h₄
  rw [lt_div_iff₀ hn,zero_mul] at h₂ h₃
  exact ⟨h₁,h₂,h₃,h₄⟩

def weight (n : ℕ) : ℕ → ℝ
  | 1 => ρ₁ n
  | 2 => ρ₂ n
  | 3 => ρ₃ n
  | 4 => ρ₄ n
  | _ => 0

def support : Finset ℕ := {1,2,3,4}

lemma support_iff (i : ℕ) : i ∈ support ↔ 1 ≤ i ∧ i ≤ 4 := by
  simp [support]; omega

lemma weight_pos : ∀ᶠ n in atTop, ∀ i ∈ support, 0 < weight n i := by
  filter_upwards [positive] with n hn
  intro i hi
  simp only [support,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2.1
  · exact hn.2.2.2

lemma matching (n : ℕ) {j : ℕ} (hj : j ≤ 3) :
    ∑ i ∈ support, weight n i*fall j i = moment coin j n := by
  interval_cases j <;>
    norm_num [support,weight,ρ₁,ρ₂,ρ₃,ρ₄,fall,Nat.descFactorial,moment_zero] <;> ring

lemma mass (n : ℕ) : ∑ i ∈ support, weight n i = 1 := by
  simpa only [fall,Nat.descFactorial_zero,Nat.cast_one,mul_one,moment_zero] using
    matching n (show 0 ≤ 3 by decide)

end Erdos749.Moment.Cubic
