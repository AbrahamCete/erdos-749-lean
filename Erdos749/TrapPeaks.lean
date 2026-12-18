import Erdos749.TrapChain

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Packets.Clusters

variable {h K : ℕ} {f φ : ℕ → ℕ}

/-!
A high upper-density test set can force logarithmic valleys of
arbitrary prescribed length for *all* its companions simultaneously.
-/

theorem valleys (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 144*(64*⌈372/ε⌉₊+20)*(2*h+4) + 48) ∧
      (∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
      (∃ᶠ L in atTop, push D L) ∧
      ∃ᶠ M in atTop, ∀ s ∈ Icc M (M+φ M), ∀ (k : ℕ) (B : Set ℕ),
        compatible D B (k+1) → ∀ u : ℕ, (window B u (2^s)).card ≤ (2*s)^k := by
  let K := ⌈372/ε⌉₊
  obtain ⟨D,h₁,h₂,hp,h₃⟩ := assembled hh (slow_scalable h K) φ
  have hK : 372 / ((K:ℝ)+6) ≤ ε := by
    have hu := (div_le_iff₀ he).mp (show 372/ε ≤ (K:ℝ) from Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨D,h₁,h₃.mono fun _ hx i hi => (sub_le_sub_left hK 1).trans (hx i hi),hp,h₂⟩

lemma pair_limit (k : ℕ) :
    Tendsto (fun j : ℕ => ((2*j:ℝ)^k)^2 / 2^j) atTop (nhds 0) := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt (k*2) (by norm_num : (1:ℝ)<2)).const_mul
    ((2:ℝ)^(k*2))
  simpa only [← pow_mul,mul_pow,mul_zero,mul_div_assoc] using hh

theorem desired.zero (hw : desired φ D) (hc : compatible D B k) : (B+B).lowerDensity = 0 := by
  refine le_antisymm ?_ (lower_nn _)
  by_contra! h
  let δ := (B+B).lowerDensity / 2
  have hd : 0 < δ := half_pos h
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (density_margin (half_lt_self h))
  obtain ⟨M,hm,h₁,h₂⟩ := (hw.and_eventually (hh.and ((pair_limit k).eventually_lt_const hd))).exists
  have hu := hm M (mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩) k B
    (fun n => (hc n).trans (Nat.le_succ k)) 0
  rw [window_zero] at hu
  have hv : preCount B (2^M) ≤ (2*(M:ℝ))^k := by
    unfold preCount
    exact_mod_cast hu
  have he : δ * (2^M:ℕ) ≤ preCount (B+B) (2^M) := h₁
  apply (not_lt_of_ge ((le_div_iff₀ (by positivity : 0 < (2:ℝ)^M)).mpr
    (show δ * (2:ℝ)^M ≤ ((2*M:ℝ)^k)^2 from ?_))) h₂
  push_cast at he
  exact he.trans ((sumset_upper B (2^M)).trans (pow_le_pow_left₀ (preCount_nn _ _) hv _))

theorem desired.unbounded (hw : desired φ D) (hb : 0 < (B+B).lowerDensity) (k : ℕ) :
    ∃ᶠ n in atTop, k < mixed D B n := by
  by_contra! h
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine hb.ne' (hw.zero (k := k+∑ n ∈ range M, mixed D B n) ?_)
  intro n
  rcases le_or_gt M n with hu|hu
  · exact (hM n hu).trans (Nat.le_add_right _ _)
  · exact (single_le_sum (f := mixed D B) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hu)).trans (Nat.le_add_left _ _)

end Erdos749.Trap
