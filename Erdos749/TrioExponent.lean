import Erdos749.TrioRun

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trio

variable {m g : ℕ} {u α : ℝ}

def loss (m : ℕ) : ℝ := (2:ℝ)^(1/(m:ℝ)) - 1
def exponent (m g : ℕ) : ℝ := 1/2 - 7*loss m/(8*g)

lemma root (hm : 0 < m) : 0 < loss m ∧ (1+loss m)^m = 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [loss,add_sub_cancel,one_div]
  exact ⟨sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity)),
    Real.rpow_inv_natCast_pow (by norm_num) hm.ne'⟩

lemma le_loss (hm : 0 < m) (hu : 0 ≤ u) (hp : 2 ≤ (1+u)^m) : loss m ≤ u := by
  have hh := root hm
  have h : (1+loss m)^m ≤ (1+u)^m := hh.2.le.trans hp
  have := (pow_le_pow_iff_left₀ (by linarith : 0 ≤ 1+loss m) (by linarith) hm.ne').mp h
  linarith

lemma wrap_room (hm : 0 < m) : ∃ v, loss m < v ∧ (1+v)^(m-1) < 2 := by
  have hh := root hm
  have he : (1+loss m)^(m-1) < 2 :=
    (pow_lt_pow_right₀ (by linarith : 1 < 1+loss m) (by omega : m-1 < m)).trans_eq hh.2
  have hc : ContinuousAt (fun x : ℝ => (1+x)^(m-1)) (loss m) := by fun_prop
  have hv : ∀ᶠ x in 𝓝 (loss m), (1+x)^(m-1) < 2 := hc.eventually_lt continuousAt_const he
  exact ((eventually_mem_nhdsWithin (a := loss m) (s := Set.Ioi (loss m))).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists

/-- An improved fixed-cap exponent from sharded prime digits,
spherical thinning and three interval-dependent views. -/
theorem power_growth (hm : 0 < m) (hg : 2 ≤ g) (ho : 2^m ≤ 2*g)
    (ha : 0 ≤ α) (hα : α < exponent m g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  let u := loss m
  have hu : 0 < u := (root hm).1
  obtain ⟨v,hv,hw⟩ := wrap_room hm
  change u < v at hv
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have he : 0 < 4*g - 7*u - 8*α*g := by
    change α < 1/2 - 7*u/(8*g) at hα
    field_simp at hα
    linarith
  obtain ⟨B,hB⟩ := exists_nat_gt
    (max (max 16384 (1/(v-u))) ((9*α+28)/(4*g-7*u-8*α*g)))
  obtain ⟨hb,hk⟩ := max_lt_iff.mp hB
  obtain ⟨hb,hq⟩ := max_lt_iff.mp hb
  have hb' : 16384 < B := by exact_mod_cast hb
  have hB' : 0 < (B:ℝ) := by linarith
  have hbg : 16384 ≤ 4*B*g := by
    exact (by omega : 16384 ≤ 4*B).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < g))
  let d := ⌊u*B⌋₊+1
  have hd : u*B < d := by simpa [d] using Nat.lt_floor_add_one (u*B)
  have hd' : (d:ℝ) ≤ u*B+1 := by
    simpa [d] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ u*B)) 1
  have hf : 2*B^m ≤ (B+d)^m := by
    have hh : (1+u)*B ≤ (B:ℝ)+d := by linarith
    have h₀ := pow_le_pow_left₀ (by positivity) hh m
    rw [mul_pow,show (1+u)^m = 2 from (root hm).2] at h₀
    exact_mod_cast h₀
  have hwrap : (B+d)^(m-1) ≤ 2*B^(m-1) := by
    have hq' := (div_lt_iff₀ (by linarith : 0 < v-u)).mp hq
    have hh : (B:ℝ)+d ≤ (1+v)*B := by linarith
    have h₀ := pow_le_pow_left₀ (by positivity) hh (m-1)
    rw [mul_pow] at h₀
    exact_mod_cast h₀.trans (mul_le_mul_of_nonneg_right hw.le (by positivity))
  have hs : α*(2*(4*(B:ℝ)*g)+9) + (7*d+21) < 4*(B:ℝ)*g := by
    have := (div_lt_iff₀ he).mp hk
    linarith
  have hj : 7*d+22 ≤ 4*B*g := by
    have ht : 7*d+21 < 4*B*g := by
      exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left
        (by positivity : 0 ≤ α*(2*(4*(B:ℝ)*g)+9))) hs
    omega
  let a := scheme hm (by omega : 0 < B) hf hwrap hg ho hbg hj
  obtain ⟨A,hA,hc,h⟩ := a.growth
  refine ⟨A,hA,hc,h α ?_⟩
  change α*((2*(4*B*g)+2+3+4:ℕ):ℝ) < ((4*B*g-(7*d+16+5):ℕ):ℝ)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

end Erdos749.Trio
