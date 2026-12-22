import Erdos749.FaultTrade

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ}

lemma peak (h : ∀ t < 2*N, sumRep A t ≤ C) : height (box A N) ≤ C := by
  apply height_le.mpr
  intro t
  rcases t.lt_or_ge (2*N) with ht|ht
  · apply le_trans _ (h t ht)
    rw [sumRep_eq]
    apply card_le_card
    rintro ⟨x,y⟩ hp
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr he,(mem_box.mp hx).2,(mem_box.mp hy).2⟩
  have he : solutions (box A N) (box A N) t = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ hu
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hu
    have := (mem_box.mp hx).1
    have := (mem_box.mp hy).1
    dsimp only at *
    omega
  rw [ways,he,card_empty];exact Nat.zero_le _

lemma pairs (A : Set ℕ) (N : ℕ) :
    (box (A+A) N).card ≤ (box A N).card^2 := by
  rw [sq,← card_product]
  apply le_trans _ (card_image_le (f:=fun u : Pair => u.1+u.2))
  apply card_le_card
  intro t ht
  obtain ⟨ht,h⟩ := mem_box.mp ht
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp h
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_box.mpr ⟨by omega,hx⟩,
    mem_box.mpr ⟨by omega,hy⟩⟩,he⟩

lemma rich (h : 4^n ≤ 4^b*(box (A+A) (4^n)).card) :
    2^n ≤ 2^b*(box A (4^n)).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul 2 b,mul_comm n,mul_comm b,pow_mul,pow_mul 2 2 b]
  exact h.trans (Nat.mul_le_mul_left _ (pairs ..))

theorem density_trade
    (hs : 4^n ≤ 4^b*(box (A+A) (4^n)).card)
    (hc : ∀ t < 2*4^n, sumRep A t ≤ C)
    (he : Encoded (box A (4^n)) n d) :
    n < (b+d+1)*2^depth C :=
  encoded_trade (peak hc) (box_range ..) (rich hs) he

lemma enough (h : 0 < (A+A).lowerDensity) :
    ∃ b : ℕ, ∀ᶠ n in atTop, 4^n ≤ 4^b*(box (A+A) (4^n)).card := by
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  obtain ⟨b,hb⟩ := (hg.eventually (eventually_gt_atTop (1/(A+A).lowerDensity))).exists
  have hr : 1/(4:ℝ)^b < (A+A).lowerDensity := by
    rw [div_lt_iff₀ h,mul_comm] at hb
    exact (div_lt_iff₀ (by positivity)).mpr hb
  have hh : ∀ᶠ n : ℕ in atTop, 1/(4:ℝ)^b < (A+A).partialDensity Set.univ n :=
    eventually_lt_of_lt_liminf hr (isBoundedUnder_of_eventually_ge (a:=0) (by
      filter_upwards with n
      rw [partial_eq,preCount];positivity))
  refine ⟨b,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 4)).eventually hh] with n hn
  rw [partial_eq,preCount,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm _ ((4:ℝ)^b)] at hn
  exact_mod_cast hn.le

def Abundant (A : Set ℕ) :=
  ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, 2^n ≤ 2^(n/r)*(box A (4^n)).card

end Erdos749.Fault
