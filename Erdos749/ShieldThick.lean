import Erdos749.PrismMean

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! A free low radix preserves both the efficiency and the
diagonal bound of a tile. It can therefore buy arbitrarily small
fourth-power mass without changing either of the first two prices. -/

variable {a ε β : ℝ} {M : ℕ}

lemma thicken (s : Tile a ε) (hM : 0 < M) :
    ∃ t : Tile a ε, t.L = M*s.L ∧ t.U = M*s.U := by
  have he (n) : (wide (M*s.L) (rect M (range M) s.S) n).card ≤
      M*(wide s.L s.S (n/M)).card := by
    refine (wide_rect (Subset.refl _) _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range M)
  refine ⟨⟨M*s.L,rect M (range M) s.S,M*s.U,Nat.mul_pos hM s.Lpos,
    Nat.mul_pos hM s.Upos,rect_lt (Subset.refl _) s.size,
    fun n => (he n).trans (Nat.mul_le_mul_left M (s.all _)),?_,?_⟩,rfl,rfl⟩
  · intro j hj c hc
    obtain ⟨⟨x,i⟩,hh,rfl⟩ := mem_image.mp hj
    obtain ⟨hx,hi⟩ := mem_product.mp hh
    have hl := mem_range.mp hx
    refine (Nat.cast_le.mpr (he _)).trans ?_
    dsimp only [Prism.join]
    rw [split_target hl,Nat.cast_mul,Nat.cast_mul,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (s.special _ hi _ (carry hl hl hc)) (Nat.cast_nonneg _)
  rw [rect_card (Subset.refl _) s.S,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have h : (0:ℝ) < M := by positivity
  convert s.mass using 1
  field_simp

lemma thick (ha : 0 < a) (he : 0 < ε) (hβ : 0 < β) (K : ℕ) :
    ∃ t : Tile a ε, K ≤ t.U ∧ (t.L:ℝ) ≤ β*t.U^2 := by
  obtain ⟨s,hk⟩ := tiles ha he K
  obtain ⟨M,hM⟩ := exists_nat_gt ((s.L:ℝ)/β)
  have h : 0 < M := by
    have hh : (0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast hh
  obtain ⟨t,hl,hu⟩ := thicken s h
  refine ⟨t,?_,?_⟩
  · rw [hu]
    exact hk.trans (Nat.le_mul_of_pos_left _ h)
  rw [hl,hu,Nat.cast_mul,Nat.cast_mul,mul_pow,← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (show (1:ℝ) ≤ s.U by exact_mod_cast s.Upos)))
  linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hβ).mp hM).le
    (Nat.cast_nonneg (α := ℝ) M)]

end Erdos749.Moment.Shield
