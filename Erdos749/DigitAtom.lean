import Erdos749.BoxMass
import Erdos749.ProductMass

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
Fixing any one of t base-q digits leaves at most 4·q^(t−1) possible
integer sums, including all carries. The cap therefore bounds the biggest
atom of each marginal, uniformly in the chosen digit.
-/

variable {C : ℝ}

lemma decompose (q i x : ℕ) :
    x = lo q i x + q^i * part q i x + q^(i+1) * hi q (i+1) x := by
  rw [← lo_next]
  exact (Nat.mod_add_div x (q^(i+1))).symm

lemma high_lt (hq : 0 < q) (hi' : i < t) {x : ℕ} (hx : x < q^t) :
    hi q (i+1) x < q^(t-(i+1)) := by
  rw [hi,Nat.div_lt_iff_lt_mul (pow_pos hq _),← pow_add,Nat.sub_add_cancel hi']
  exact hx

def fiber (F : Finset ℕ) (q i a : ℕ) := F.filter fun x => part q i x = a

lemma support_count (hq : 0 < q) (hf : F ⊆ range (q^t)) (hi' : i < t) (a : ℕ) :
    (support (fiber F q i a)).card ≤ 4*q^(t-1) := by
  let S := (range (2*q^i)) ×ˢ (range (2*q^(t-(i+1))))
  let f := fun z : Pair => z.1 + 2*(q^i*a) + q^(i+1)*z.2
  have he : support (fiber F q i a) ⊆ S.image f := by
    intro n hn
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_support.mp hn
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨(lo q i x+lo q i y,hi q (i+1) x + hi q (i+1) y),?_,?_⟩
    · have h₁ := Nat.mod_lt x (pow_pos hq i)
      have h₂ := Nat.mod_lt y (pow_pos hq i)
      have h₃ := high_lt hq hi' (mem_range.mp (hf hx))
      have h₄ := high_lt hq hi' (mem_range.mp (hf hy))
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [lo]; omega),
        mem_range.mpr (by dsimp only; omega)⟩
    · have h₁ := decompose q i x
      have h₂ := decompose q i y
      rw [ha] at h₁
      rw [hb] at h₂
      dsimp only [f]
      linarith only [h₁,h₂]
  apply ((card_le_card he).trans card_image_le).trans_eq
  rw [show S.card = 2*q^i*(2*q^(t-(i+1))) by simp [S],
    show t-1 = i+(t-(i+1)) by omega,pow_add]
  ring

lemma square_count (hg : G ⊆ F) (hc : BoundedRep F C) :
    (G.card:ℝ)^2 ≤ (support G).card * C := by
  have hm : ∀ p ∈ pairs G, total p ∈ support G := fun _ h => mem_image_of_mem _ h
  have hh := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one,pairs,card_product,Nat.cast_mul,← sq] at hh
  rw [← hh]
  refine (sum_le_sum (g := fun _ => C) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro n _
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (show (ways G G n : ℝ) ≤ ways F F n by exact_mod_cast ways_mono hg hg n).trans (hc n)

lemma atom_bound (h : F.Nonempty) (hq : 0 < q) (hf : F ⊆ range (q^t))
    (hc : BoundedRep F C) (hi' : i < t) (a : ℕ) :
    law F q i a ≤ √(4*(q:ℝ)^(t-1)*C) / F.card := by
  have hn : 0 ≤ C := (show 0 ≤ reps F 0 from Nat.cast_nonneg _).trans (hc 0)
  refine div_le_div_of_nonneg_right ?_ (card_pos_real h).le
  apply le_sqrt_of_sq_le
  refine (square_count (G := fiber F q i a) (filter_subset _ _) hc).trans
    (mul_le_mul_of_nonneg_right ?_ hn)
  exact_mod_cast support_count hq hf hi' a

theorem mass_moment (h : F.Nonempty) (ht : 0 < t) (hq : 0 < q)
    (hf : F ⊆ range (q^t)) (hc : BoundedRep F C) (hC : C < (2:ℝ)^t) :
    (mass F q t F / 2) ^ (2^t:ℕ) * (F.card:ℝ)^2 ≤ 4*(q:ℝ)^(t-1)*C := by
  have hn : 0 ≤ C := (show 0 ≤ reps F 0 from Nat.cast_nonneg _).trans (hc 0)
  have he (n) : ways F F n < 2^t := by
    exact_mod_cast (show (ways F F n:ℝ) < 2^t from (hc n).trans_lt hC)
  have hu := mass_ceiling h hq hf he (div_nonneg (sqrt_nonneg _) (card_pos_real h).le)
    (fun _ hi' a _ => atom_bound h hq hf hc hi' a)
  have hh := (le_div_iff₀ (card_pos_real h)).mp hu
  have hx := pow_le_pow_left₀ (mul_nonneg (pow_nonneg
    (div_nonneg (mass_nn _ _ _ _) (by norm_num)) _) (card_pos_real h).le) hh 2
  rw [mul_pow,← pow_mul,← pow_succ,Nat.sub_add_cancel ht,sq_sqrt (by positivity)] at hx
  exact hx

end Erdos749.Width.Blocks
