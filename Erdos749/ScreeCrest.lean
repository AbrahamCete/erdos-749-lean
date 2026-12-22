import Erdos749.ScreeCurb

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Scree
open Packets Fault Basalt

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}


variable {A : Set ℕ} {α β δ η : ℝ}
def crowded (F : Finset ℕ) (n u d : ℕ) :=
  (middle n u).filter fun i => ¬ Free F n 2 d i

lemma pays (hf : F.Nonempty) (hi : i ≤ n) (h : ¬ Free F n 2 d i) :
    1 ≤ (4:ℝ)^d * (coupon F n i)^2 := by
  have hp : (0:ℝ) < labels F i := by exact_mod_cast labels_pos hf i
  have he : labels F i ≤ 2^(n-i+d) := le_of_not_gt (mt free_iff.mpr h)
  have he' : (2:ℝ)^i * labels F i ≤ 2^d * 2^n := by
    exact_mod_cast (show 2^i*labels F i ≤ 2^d*2^n from
      (Nat.mul_le_mul_left _ he).trans_eq (by rw [← pow_add,← pow_add,show i+(n-i+d)=d+n by omega]))
  have hl : 1 ≤ (2:ℝ)^d * coupon F n i := by
    rw [coupon,mul_min_of_nonneg _ _ (by positivity),le_min_iff,mul_one,← mul_div_assoc,
      le_div_iff₀ (by positivity),one_mul]
    exact ⟨one_le_pow₀ (by norm_num),he'⟩
  have hh := pow_le_pow_left₀ (by norm_num) hl 2
  rwa [one_pow,mul_pow,← pow_mul,mul_comm d,pow_mul,show (2:ℝ)^2=4 by norm_num] at hh

lemma billable (hf : F.Nonempty) (n u d : ℕ) :
    ((crowded F n u d).card:ℝ) / 4^d ≤ meter F n (middle n u) := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  have hh := sum_le_sum (s:=crowded F n u d) fun i hi =>
    pays hf (show i ≤ n by have := (inside (mem_filter.mp hi).1).2;omega) (mem_filter.mp hi).2
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem crossings (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (hj : 0 < j) (ht : ∀ u, ∃ᶠ n in atTop, j ≤ (crowded (Erdos749.box A (4^n)) n u d).card) :
    (A+A).lowerDensity ≤ 3*((C-2:ℕ):ℝ)*4^d/j := by
  by_cases hp : 0 < (A+A).lowerDensity
  · have hh : Persistent A ((j:ℝ)/4^d) := by
      obtain ⟨b,hb⟩ := enough hp
      intro u
      apply ((ht u).and_eventually hb).mono
      intro n hn
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.1) (by positivity)).trans
        (billable (cardinal (rich hn.2)) ..)
    exact (ceiling hc (by positivity) hh).trans_eq (by rw [div_div_eq_mul_div])
  · exact (le_of_not_gt hp).trans (by positivity)

/-- Nineteen economical interior covers along an unbounded sequence of
horizons already impose a density gap at eventual ordered cap eight.
Different arithmetic steps, including zero, are allowed at each cut. -/
theorem nineteen (hc : ∀ᶠ t in atTop, sumRep A t ≤ 8)
    (ht : ∀ u, ∃ᶠ n in atTop, 19 ≤
      #((middle n u).filter fun i => ∃ (q : ℕ) (U : Finset ℕ), U.card ≤ 2^(n-i) ∧
        ∀ x ∈ Erdos749.box A (4^n), ∃ y ∈ U, ∃ j < 4^i, x = y+q*j)) :
    (A+A).lowerDensity ≤ 18/19 := by
  have hh (u) : ∃ᶠ n in atTop, 19 ≤ (crowded (Erdos749.box A (4^n)) n u 0).card := by
    apply (ht u).mono
    intro n hn
    refine hn.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi,q,U,hU,hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun h => hU.not_gt (h.lines q hu)⟩
  exact (crossings hc (by decide : 0 < 19) hh).trans_eq (by norm_num)

theorem divergent (hc : ∀ᶠ t in atTop, sumRep A t ≤ C)
    (h : ∀ M : ℝ, ∃ᶠ n in atTop,
      M ≤ meter (Erdos749.box A (4^n)) n (middle n 0)) :
    (A+A).lowerDensity = 0 := by
  apply le_antisymm
  · by_contra! h'
    have hp : 0 < √(A+A).lowerDensity := Real.sqrt_pos.mpr h'
    have he := regular hc hp (by rw [Real.sq_sqrt h'.le];linarith)
    let L := 6*((C-2:ℕ):ℝ)+error √(A+A).lowerDensity
    obtain ⟨n,hn,hu⟩ := ((h ((L+1)/(A+A).lowerDensity)).and_eventually he).exists
    have hm := hu 0 (Nat.zero_le _)
    rw [pow_zero,div_one, Real.sq_sqrt h'.le] at hm
    rw [div_le_iff₀ h'] at hn
    unfold L at hn; linarith
  apply lower_from_partial
  filter_upwards with n
  rw [partial_eq,preCount];positivity

end Erdos749.Scree
