import Erdos749.Peaks

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets.Lift

variable {p : ℕ} [Fact p.Prime]

/-!
A short certificate for the three parabolas used as a single low digit.
For odd prime p > 7 one can avoid the three degenerate slope pairs.
-/

def squareFiber (c : ZMod p) := univ.filter (fun t : ZMod p => t^2 = c)

lemma square_few (c : ZMod p) : (squareFiber c).card ≤ 2 := by
  by_cases he : squareFiber c = ∅
  · simp [he]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  refine le_trans (card_le_card ?_) (card_le_two (a := x) (b := -x))
  intro y hy
  rw [mem_insert, mem_singleton]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp
    ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)

lemma char_not_two (hp : 7 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ringChar.eq _ p]
  omega

lemma two_nz (hp : 7 < p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))

lemma three_nz (hp : 7 < p) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))

lemma nonsquare_power (hp : 7 < p) {m : ZMod p} (hm : ¬ IsSquare m) :
    m ^ (Fintype.card (ZMod p)/2) = -1 := by
  have hn : m ≠ 0 := fun h => hm (h.symm ▸ IsSquare.zero)
  have he := FiniteField.odd_card_of_char_ne_two (char_not_two hp)
  have hs : (m ^ (Fintype.card (ZMod p)/2))^2 = 1 := by
    rw [← pow_mul,show Fintype.card (ZMod p)/2 * 2 = Fintype.card (ZMod p)-1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one _ hn
  exact (sq_eq_one_iff.mp hs).resolve_left ((FiniteField.isSquare_iff (char_not_two hp) hn).not.mp hm)

lemma square_dichotomy (hp : 7 < p) {m : ZMod p} (hm : ¬ IsSquare m) (z : ZMod p) :
    (∃ t, z = t^2) ∨ ∃ t, z = m*t^2 := by
  by_cases hz : IsSquare z
  · exact Or.inl (IsSquare.exists_sq _ hz)
  have hm' : m ≠ 0 := fun h => hm (h.symm ▸ IsSquare.zero)
  have hz' : z ≠ 0 := fun h => hz (h.symm ▸ IsSquare.zero)
  have he : IsSquare (z/m) := by
    rw [FiniteField.isSquare_iff (char_not_two hp) (div_ne_zero hz' hm'),div_pow,
      nonsquare_power hp hz,nonsquare_power hp hm,div_self (by simp)]
  obtain ⟨t,ht⟩ := IsSquare.exists_sq _ he
  exact Or.inr ⟨t,((div_eq_iff hm').mp ht).trans (mul_comm _ _)⟩

theorem admissible (hp : 7 < p) :
    ∃ m : ZMod p, ¬ IsSquare m ∧ m+1 ≠ 0 ∧ 3*m+1 ≠ 0 ∧ m+3 ≠ 0 := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (char_not_two hp)
  have ha' : a ≠ 0 := fun h => ha (h.symm ▸ IsSquare.zero)
  let S := squareFiber (-1/a) ∪ squareFiber (-1/(3*a)) ∪ squareFiber (-3/a) ∪ {0}
  have hs : S.card ≤ 7 := by
    unfold S
    apply (card_union_le _ _).trans
    rw [card_singleton]
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add (square_few _) (square_few _))) (square_few _))) _
  have ht : S.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    exact hs.trans_lt hp
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card ht
  simp only [S,mem_union,mem_singleton,squareFiber,mem_filter,mem_univ,true_and,
    not_or] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,hn⟩ := ht
  refine ⟨a*t^2,?_,?_,?_,?_⟩
  · intro h
    apply ha
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] using
      h.div (show IsSquare (t^2) from ⟨t,sq t⟩)
  · intro h
    exact h₁ ((eq_div_iff ha').mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left h)))
  · intro h
    rw [← mul_assoc] at h
    exact h₂ ((eq_div_iff (mul_ne_zero (three_nz hp) ha')).mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left h)))
  · intro h
    exact h₃ ((eq_div_iff ha').mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left h)))

end Erdos749.Packets.Lift
