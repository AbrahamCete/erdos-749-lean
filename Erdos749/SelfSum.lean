import Erdos749.Monic

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Packets

variable {p k : ℕ} [Fact p.Prime]

/-! A sum fixes the first coordinate in the prime field. Its carry
then leaves at most two choices for the second-coordinate sum. -/

lemma two_carries (x y : ℕ) {b : ℕ} (h : 0 < b) :
    (x+y)/b = x/b + y/b ∨ (x+y)/b = x/b + y/b + 1 := by
  have he : x+y = (x%b + y%b) + b * (x/b + y/b) := by
    rw [mul_add]
    linarith [Nat.mod_add_div x b, Nat.mod_add_div y b]
  have hs : (x%b+y%b)/b < 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    linarith [Nat.mod_lt x h, Nat.mod_lt y h]
  have hh : (x+y)/b = (x%b+y%b)/b+(x/b+y/b) := by
    rw [he, Nat.add_mul_div_left _ _ h]
  rw [hh]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hs) with he' | he' <;>
    simp [he', add_comm]

lemma sum_equation (c : Coeff p k) (a : ZMod p) {s n x y : ℕ}
    (hx : x ∈ graph (poly c a)) (hy : y ∈ graph (poly c a))
    (he : x+y=s) (hn : x/p + y/p = n) :
    (x:ZMod p) ∈ (equation c a s n).roots.toFinset ∨ equation c a s n = 0 := by
  by_cases h : equation c a s n = 0
  · exact Or.inr h
  left
  rw [Multiset.mem_toFinset, mem_roots h, IsRoot.def, equation, eval_sub, eval_add,
    eval_comp, eval_neg, eval_sub, eval_X, eval_C, eval_C]
  have hs : -((x:ZMod p) - s) = (y:ZMod p) := by rw [← he, Nat.cast_add]; ring
  rw [hs, mem_graph_eval hx, mem_graph_eval hy, ← Nat.cast_add, hn, sub_self]

theorem graph_self (c : Coeff p k) (a : ZMod p) (hk : 2 < k)
    (he : Even k) (hp : 2 < p) (n : ℕ) :
    ways (graph (poly c a)) (graph (poly c a)) n ≤ 2*k := by
  let rootsAt := fun t : ℕ => (equation c a n t).roots.toFinset
  have hcard (t : ℕ) : (rootsAt t).card ≤ k :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (equation_props c a n t hk he hp).1)
  have hbound := (card_union_le (rootsAt (n/p)) (rootsAt (n/p - 1))).trans
    (Nat.add_le_add (hcard _) (hcard _))
  rw [two_mul]
  apply le_trans _ hbound
  refine card_le_card_of_injOn (fun z : Pair => (z.1 : ZMod p)) ?_ ?_
  · intro z hz
    obtain ⟨⟨hx,hy⟩,hs⟩ := mem_solutions.mp hz
    have hh := two_carries z.1 z.2 (b := p) (by omega)
    rw [hs] at hh
    rcases hh with h | h
    · exact mem_union_left _ ((sum_equation c a hx hy hs h.symm).resolve_right
        (equation_props _ _ _ _ hk he hp).2)
    · exact mem_union_right _ ((sum_equation c a hx hy hs (show z.1/p + z.2/p = n/p-1 by rw [h, Nat.add_sub_cancel])).resolve_right
        (equation_props _ _ _ _ hk he hp).2)
  · intro z hz w hw h
    have ha := graph_inj _ (mem_solutions.mp hz).1.1 (mem_solutions.mp hw).1.1 h
    have := (mem_solutions.mp hz).2
    have := (mem_solutions.mp hw).2
    exact Prod.ext ha (by omega)

end Erdos749.Packets
