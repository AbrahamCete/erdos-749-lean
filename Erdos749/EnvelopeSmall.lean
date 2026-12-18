import Erdos749.EnvelopeBands

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! The quantitative window estimate implies uniform subpower
growth, not merely a conclusion along a subsequence of scales. -/

lemma polynomial (a k : ℕ) :
    ∀ᶠ s : ℕ in atTop, (1+5*(s*a))^k ≤ 2^s := by
  let c : ℕ := 1+5*a
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul
    ((c:ℝ)^k)
  have he := hh.eventually_lt_const (by simp : (c:ℝ)^k*0 < 1)
  filter_upwards [he,eventually_ge_atTop 1] with s h hs
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at h
  have hw : (c*s)^k < 2^s := by exact_mod_cast h
  exact (Nat.pow_le_pow_left (by unfold c; nlinarith : 1+5*(s*a) ≤ c*s) k).trans hw.le

def faint (B : Set ℕ) :=
  ∀ a : ℕ, 0 < a → ∀ᶠ N in atTop, ∀ u, (window B u N).card^a ≤ N

lemma squeeze (ha : 0 < a) (hN : 2^((s+1)*(4*a)) ≤ N) :
    ∃ j ≥ s, N ≤ 2^(j*(4*a)) ∧ 2*j*a ≤ Nat.log 2 N := by
  let x := Nat.log 2 N
  let j := x/(4*a)
  have hp : 0 < 4*a := by omega
  have hs : s+1 ≤ j :=
    (Nat.le_div_iff_mul_le hp).mpr (Nat.le_log_of_pow_le (by decide) hN)
  have hl : j*(4*a) ≤ x := Nat.div_mul_le_self x _
  refine ⟨j+1,by omega,?_,le_trans ?_ hl⟩
  · have hh : x < (j+1)*(4*a) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self j)
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) hh)
  · nlinarith only [Nat.mul_le_mul_right a (show 1 ≤ j by omega)]

lemma uniform (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hc : compatible (host f) B k) : faint B := by
  intro a ha
  have he := ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    ((he.eventually_ge_atTop (k+2+4*a*(k+2))).and (polynomial (4*a) k))
  filter_upwards [eventually_ge_atTop (2^((s+1)*(4*a)))] with N hN u
  obtain ⟨j,hj,h₁,h₂⟩ := squeeze ha hN
  obtain ⟨hh,hp⟩ := hs j hj
  change k+2+4*a*(k+2) ≤ f (2^j) at hh
  have hz : window B u N ⊆ window B u (2^(j*(4*a))) := by
    intro x hx
    obtain ⟨hl,hu,hx⟩ := mem_window.mp hx
    exact mem_window.mpr ⟨hl,by omega,hx⟩
  have hm := windows hf (by omega : k+2 ≤ f (2^j)) (by omega : 4*a*(k+2) ≤ f (2^j))
    (show compatible (host f) B (k+1) from fun n => (hc n).trans (Nat.le_succ k)) u
  have hw := (card_le_card hz).trans (hm.trans (Nat.mul_le_mul_left _ hp))
  have hn : N ≠ 0 := ne_of_gt ((by positivity : 0 < 2^((s+1)*(4*a))).trans_le hN)
  rw [← pow_add,← two_mul] at hw
  refine (Nat.pow_le_pow_left hw _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) h₂).trans (Nat.pow_log_le_self _ hn)

end Erdos749.Trap.Envelope
