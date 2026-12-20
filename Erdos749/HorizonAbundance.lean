import Erdos749.HorizonWeight

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}


variable {z : Prism.Tile δ ε}

lemma frequent (z : Prism.Tile δ ε) (he : ε ≤ 1/2) :
    ∃ i ∈ z.S, ((z.U:ℝ)/2)^3 ≤ (tags i z.L z.S).card := by
  have hl := z.Lpos
  have hu := z.Upos
  have hx : (z.L:ℝ)*(z.U/2:ℝ) < (z.S.card:ℝ)^2 := by
    have hh := lt_of_le_of_lt (by linarith : 1/2 ≤ 1-ε) z.mass
    rw [lt_div_iff₀ (by positivity)] at hh
    linarith only [hh]
  have hs : (z.S.card:ℝ) ≤ z.L := by exact_mod_cast card_le_card z.size |>.trans (card_range _).le
  have hi : (z.U:ℝ)/2 < z.S.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) z.L)
    exact hx.trans_le (by rw [sq];gcongr)
  have hn : 0 < (z.S.card:ℝ) := lt_trans (by positivity) hi
  obtain ⟨i,h,ht⟩ := popular hl (card_pos.mp (by exact_mod_cast hn : 0 < z.S.card))
  refine ⟨i,h,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z.L^2 by positivity)
  apply le_trans _ ht
  calc
    _ = ((z.L:ℝ)*(z.U/2:ℝ))^2*(z.U/2:ℝ) := by ring
    _ ≤ ((z.S.card:ℝ)^2)^2*z.S.card := by gcongr
    _ = _ := by ring

/-- On one anchor every shell contributes an absolute amount of weight,
even if the underlying tile was thickened by a large factor. -/
theorem abundant (h : Prism.Pattern u r z a) (hu : 1 ≤ u) (he : ε ≤ 1/2) :
    ∃ i < z.L, wt a (anchor i z.L) = u/z.U ∧
      ∀ m : ℕ, 0 < m → (1/164:ℝ)^3 ≤ weightSum a (family i z.L m) := by
  obtain ⟨i,hi,ht⟩ := frequent z he
  refine ⟨i,mem_range.mp (z.size hi),first h hi,fun m hm => ?_⟩
  apply le_trans _ (many h hi hm)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (show 0 ≤ (r^2/164)^3 by positivity))
  rw [← mul_pow,h.scale]
  have hp := z.Upos
  apply pow_le_pow_left₀ (by norm_num)
  field_simp
  linarith

end Erdos749.Moment.Horizon
