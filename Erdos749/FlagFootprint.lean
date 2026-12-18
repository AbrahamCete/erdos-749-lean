import Erdos749.FlagCover

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

lemma growth (h : avoids F V q L) (hv : Alphabet V q M) (hq : 0 < q) (j : ℕ) :
    modCount F (q^(j+1)) * V.card ≤ modCount F (q^j) * (2*q*L) := by
  let r := q^j
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨G,hg,he,hi⟩ := representatives F (r*q)
  have ht : Set.MapsTo (key r q) (G ×ˢ V : Finset Pair) (bins F r q) :=
    fun z hz => key_mem hr hq hv (show z ∈ F ×ˢ V from
      mem_product.mpr ⟨hg (mem_product.mp hz).1,(mem_product.mp hz).2⟩)
  have hh (n : ℕ) (_ : n ∈ bins F r q) : (row G V q r n).card ≤ L := by
    obtain ⟨T,hs,hc,hu⟩ := extract (V := V) (n := n) hr hi
    exact hc.ge.trans (h _ (hs.trans hg) ⟨j,hu⟩)
  have hu : (bins F r q).card ≤ modCount F r * (2*q) := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact le_rfl
  rw [pow_succ,← he,← card_product,card_eq_sum_card_fiberwise ht]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

lemma thin {α β : ℕ} (h : avoids F V (p^β) L) (hv : Alphabet V (p^β) M)
    (hp : 0 < p) (hm : 0 < V.card) (hb : 2*p^β*L ≤ p^α * V.card) :
    Thin F p α β 1 := by
  intro j
  rw [pow_mul,pow_mul,one_mul]
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact (Nat.mod_one x).trans (Nat.mod_one y).symm
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ hm
    refine (growth h hv (by positivity) j).trans ?_
    rw [pow_succ (p^α),mul_assoc ((p^α)^j)]
    exact Nat.mul_le_mul ih hb

lemma subchoice (ht : ¬ avoids F V q L) :
    ∃ T ⊆ F, selected V q T ∧ T.card = L+1 := by
  unfold avoids at ht
  push Not at ht
  obtain ⟨T,hs,⟨j,⟨f⟩⟩,hu⟩ := ht
  obtain ⟨U,hr,he⟩ := exists_subset_card_eq hu
  exact ⟨U,hr.trans hs,⟨j,⟨⟨f.center,f.mark,fun x hx => f.mem x (hr hx),
    f.inj.mono hr,fun x hx => f.eq x (hr hx)⟩⟩⟩,he⟩

theorem wide {α β e : ℕ} (hv : Alphabet V (p^β) M)
    (hp : 0 < p) (hm : 0 < V.card) (hb : 2*p^β*L ≤ p^α * V.card)
    (hf : F ⊆ range (p^(extent α β k * e))) (hc : Cap F k)
    (hh : 3^k * p^(cost α β k * e) < F.card) :
    ∃ T ⊆ F, selected V (p^β) T ∧ T.card = L+1 := by
  have ht : ¬ avoids F V (p^β) L := by
    intro ha
    have hu := finite_projection hp (by decide : 0 < 1) hf hc (thin ha hv hp hm hb)
    exact hh.not_ge (by simpa only [mul_one] using hu)
  exact subchoice ht

end Erdos749.Trap.Flag
