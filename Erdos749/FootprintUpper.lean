import Erdos749.FootprintEnvelope

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
Any positive upper sumset density gives critical mass in arbitrarily
large prefixes, so the finite budget bounds all partial sums.
-/

theorem large_prefix (hd : 0 < (A+A).upperDensity) (k : ℕ) :
    ∃ m ≥ k, (A+A).upperDensity * (4:ℝ)^m / 8 < (preCount A (4^m))^2 := by
  have hl : ∀ᶠ N in atTop, 0 ≤ (A+A).partialDensity Set.univ N :=
    Eventually.of_forall fun N => by
      rw [partial_eq]
      exact div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _)
  have he := frequently_lt_of_lt_limsup
    (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le (half_lt_self hd)
  obtain ⟨N,hn,hN⟩ := (he.and_eventually (eventually_ge_atTop (4^k))).exists
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near hp (by decide : 1 < 4)
  have hj : k ≤ j := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (hN.trans_lt h₂))
  refine ⟨j+1,by omega,?_⟩
  have hm : preCount A N ≤ preCount A (4^(j+1)) :=
    Nat.cast_le.mpr (card_le_card fun _ h =>
      mem_box.mpr ⟨(mem_box.mp h).1.trans h₂,(mem_box.mp h).2⟩)
  rw [partial_eq,lt_div_iff₀ (by positivity : 0 < (N:ℝ))] at hn
  change (A+A).upperDensity / 2 * N < preCount (A+A) N at hn
  refine lt_of_le_of_lt ?_ (hn.trans_le ((sumset_upper A N).trans
    (pow_le_pow_left₀ (preCount_nn _ _) hm _)))
  have hh : (4:ℝ)^j ≤ N := by exact_mod_cast h₁
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hh hd.le]

lemma nonempty_of_upper (hd : 0 < (A+A).upperDensity) : A.Nonempty := by
  obtain ⟨m,_,hm⟩ := large_prefix hd 0
  have hp : 0 < (box A (4^m)).card := by
    by_contra! h
    rw [preCount,Nat.eq_zero_of_le_zero h] at hm
    simp at hm
    have := mul_pos hd (show 0 < (4:ℝ)^m by positivity)
    linarith
  obtain ⟨a,ha⟩ := card_pos.mp hp
  exact ⟨a,(mem_box.mp ha).2⟩

theorem toll_budget (hc : GlobalCap A C) (hd : 0 < (A+A).upperDensity) (k : ℕ) :
    ∑ i ∈ range k, toll A i ≤ 48*C/(A+A).upperDensity := by
  obtain ⟨m,hm,hh⟩ := large_prefix hd k
  have ht := prefix_budget hc m
  have hn := sum_nonneg (s := range (m+1)) (fun i _ => toll_nn A i)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ m+1))
    (fun i _ _ => toll_nn A i)).trans ?_
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^m by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left hh.le hn]

theorem toll_summable (hc : GlobalCap A C) (hd : 0 < (A+A).upperDensity) :
    Summable (toll A) := summable_of_sum_range_le (toll_nn A) (toll_budget hc hd)

end Erdos749.Projection
