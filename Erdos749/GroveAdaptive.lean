import Erdos749.GroveGauge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Explicit recovery of the available finite horizon near each scale.
The exponent 1/3 just pays for fitting inside a half pitch at an octave edge. -/

variable {f G : ℕ → ℕ} {A : Set ℕ}

lemma Exact.raise (h : Exact K u) (hh : K ≤ L) : Exact L u := by
  obtain ⟨S,hs,hk,hu⟩ := h
  exact ⟨S,hs,fun t => (hk t).trans hh,hu⟩

lemma space_at (hf : ∀ i, f i ≤ i/2) (hk : 48 ≤ k)
    (hb : k-1 ≤ band a) : 6 ≤ mesh f a ∧ 2^(2^(k/3)) ≤ space f a := by
  have hh : 2^(k/3)*8 ≤ mesh f a := by
    have := hf (band a)
    unfold mesh
    rw [show (8:ℕ)=2^3 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2 ≤ 2^(k/3) := Nat.le_self_pow (by omega) _
  have hd : 2^(2^(k/3))*8 ≤ 2^(width f a) := by
    rw [show (8:ℕ)=2^3 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold width room; omega)
  have : 0 < 2^(2^(k/3)) := by positivity
  unfold space
  omega

def Adaptive (A : Set ℕ) (f : ℕ → ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∃ a ≤ n,
    n*2^f (band n-1) ≤ a*2^f (band n-1) + 2*n ∧
    ∀ u ≤ 2^(2^(band n/3)), Exact (2^f (band n-1)) u → Run A a u

theorem adaptive (hf : Monotone f) (hg : Tendsto f atTop atTop)
    (hl : ∀ i, f i ≤ i/2) (h : ∀ a ∈ openSet f, Run A a (best f a)) :
    Adaptive A f := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hg 1)
  filter_upwards [tendsto_atTop.mp (log_grows (by decide : 1 < 2)) (T+48)] with n hn
  change T+48 ≤ band n at hn
  have hr := hT (band n-1) (by omega)
  have hk : f (band n-1) ≤ band n := (hl _).trans (by omega)
  obtain ⟨a,ha,hu,hh,hb⟩ := previous hf hr hk le_rfl
  have hs := space_at hl (k:=band n) (by omega) hb
  have hm := hf hb
  have ho : a ∈ openSet f := ⟨ha,hr.trans hm,hs.1⟩
  refine ⟨a,by omega,margin hk hh,fun u he hx => (h _ ho).shorten ?_⟩
  exact best_ge (he.trans hs.2) (hx.raise (Nat.pow_le_pow_right (by decide) hm))

lemma Adaptive.returns (h : Adaptive A f) (hg : Tendsto f atTop atTop) (r u : ℕ) :
    Returns A r u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hg (r+u))
  filter_upwards [h,tendsto_atTop.mp (log_grows (by decide : 1 < 2)) (T+3*u+1)] with n hn hh
  change T+3*u+1 ≤ band n at hh
  obtain ⟨a,ha,hm,hc⟩ := hn
  have hr := hT (band n-1) (by omega)
  have hu : u ≤ 2^(2^(band n/3)) :=
    (show u ≤ band n/3 by omega).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have he : u ≤ 2^f (band n-1) := (show u ≤ f (band n-1) by omega).trans Nat.lt_two_pow_self.le
  refine ⟨a,ha,?_,hc _ hu (cheap he)⟩
  have hs : 2^r ≤ 2^f (band n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := Nat.mul_le_mul_left (n-a) hs
  rw [Nat.sub_mul,Nat.sub_mul] at ht
  omega

end Erdos749.Grove
