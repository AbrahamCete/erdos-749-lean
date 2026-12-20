import Erdos749.DuetSeed

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

variable {m g : ℕ} {u α : ℝ}

def loss (m : ℕ) : ℝ := (4:ℝ)^(1/(m:ℝ)) - 1
def exponent (m g : ℕ) : ℝ := 1/2 - loss m/(2*g)

lemma root (hm : 0 < m) : 0 < loss m ∧ (1+loss m)^m = 4 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [loss,add_sub_cancel,one_div]
  exact ⟨sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity)),
    Real.rpow_inv_natCast_pow (by norm_num) hm.ne'⟩

lemma le_loss (hm : 0 < m) (hu : 0 ≤ u) (hp : 4 ≤ (1+u)^m) : loss m ≤ u := by
  have hh := root hm
  have h : (1+loss m)^m ≤ (1+u)^m := hh.2.le.trans hp
  have := (pow_le_pow_iff_left₀ (by linarith : 0 ≤ 1+loss m) (by linarith) hm.ne').mp h
  linarith

lemma wrap_room (hm : 0 < m) : ∃ v, loss m < v ∧ (1+v)^(m-1) < 4 := by
  have hh := root hm
  have he : (1+loss m)^(m-1) < 4 :=
    (pow_lt_pow_right₀ (by linarith : 1 < 1+loss m) (by omega : m-1 < m)).trans_eq hh.2
  have hc : ContinuousAt (fun x : ℝ => (1+x)^(m-1)) (loss m) := by fun_prop
  have hv : ∀ᶠ x in 𝓝 (loss m), (1+x)^(m-1) < 4 := hc.eventually_lt continuousAt_const he
  exact ((eventually_mem_nhdsWithin (a := loss m) (s := Set.Ioi (loss m))).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists

/-- Two-ended colours reduce the thinning cost to a single
fourth-power clock increment per g. -/
theorem power_growth (hm : 0 < m) (hg : 1 ≤ g) (ho : 2^m ≤ 2*g)
    (ha : 0 ≤ α) (hα : α < exponent m g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  let u := loss m
  have hu : 0 < u := (root hm).1
  obtain ⟨v,hv,hw⟩ := wrap_room hm
  change u < v at hv
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have he : 0 < g - u - 2*α*g := by
    change α < 1/2 - u/(2*g) at hα
    field_simp at hα
    linarith
  obtain ⟨B,hB⟩ := exists_nat_gt
    (max (max 16384 (1/(v-u))) ((6*α+26)/(3*(g-u-2*α*g))))
  obtain ⟨hb,hk⟩ := max_lt_iff.mp hB
  obtain ⟨hb,hq⟩ := max_lt_iff.mp hb
  have hb' : 16384 < B := by exact_mod_cast hb
  have hB' : 0 < (B:ℝ) := by linarith
  have hbg : 16384 ≤ 3*B*g := by
    exact (by omega : 16384 ≤ 3*B).trans (Nat.le_mul_of_pos_right _ hg)
  let d := ⌊u*B⌋₊+1
  have hd : u*B < d := by simpa [d] using Nat.lt_floor_add_one (u*B)
  have hd' : (d:ℝ) ≤ u*B+1 := by
    simpa [d] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ u*B)) 1
  have hf : 4*B^m ≤ (B+d)^m := by
    have hh : (1+u)*B ≤ (B:ℝ)+d := by linarith
    have h₀ := pow_le_pow_left₀ (by positivity) hh m
    rw [mul_pow,show (1+u)^m = 4 from (root hm).2] at h₀
    exact_mod_cast h₀
  have hwrap : (B+d)^(m-1) ≤ 4*B^(m-1) := by
    have hq' := (div_lt_iff₀ (by linarith : 0 < v-u)).mp hq
    have hh : (B:ℝ)+d ≤ (1+v)*B := by linarith
    have h₀ := pow_le_pow_left₀ (by positivity) hh (m-1)
    rw [mul_pow] at h₀
    exact_mod_cast h₀.trans (mul_le_mul_of_nonneg_right hw.le (by positivity))
  have hs : α*(2*(3*(B:ℝ)*g)+6) + (3*d+20) < 3*(B:ℝ)*g := by
    have := (div_lt_iff₀ (by positivity)).mp hk
    linarith
  have hj : 3*d+21 ≤ 3*B*g := by
    have ht : 3*d+20 < 3*B*g := by
      exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left
        (by positivity : 0 ≤ α*(2*(3*(B:ℝ)*g)+6))) hs
    omega
  let a := scheme hm (by omega : 0 < B) hf hwrap hg ho hbg hj
  obtain ⟨A,hA,hc,h⟩ := a.growth
  refine ⟨A,hA,hc,h α ?_⟩
  change α*((2*(3*B*g)+2+4:ℕ):ℝ) < ((3*B*g-(3*d+16+4):ℕ):ℝ)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

end Erdos749.Duet
