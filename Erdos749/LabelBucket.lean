import Erdos749.LabelFresh

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Use a common bin width throughout a block of levels. The short pairs
forced by Cauchy–Schwarz at each appreciable level have order equal
to that width, independent of the level.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def bins (F : Finset ℕ) (d : ℕ) :=
  (pairs F).filter fun p => p.1/d = p.2/d

lemma bins_near {p : Pair} (hd : 0 < d) (hp : p ∈ bins F d) :
    p.1 < p.2+d ∧ p.2 < p.1+d := by
  have he := (mem_filter.mp hp).2
  have h₁ := Nat.mod_add_div p.1 d
  rw [he] at h₁
  have h₂ := Nat.mod_add_div p.2 d
  have := Nat.mod_lt p.1 hd
  have := Nat.mod_lt p.2 hd
  omega

lemma bins_square (hd : 0 < d) (hf : F ⊆ range (N*d)) :
    F.card^2 ≤ N*(bins F d).card := by
  let v (i : ℕ) := F.filter fun x => x/d = i
  have he : Set.MapsTo (·/d) F (range N) :=
    fun _ h => mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (mem_range.mp (hf h)))
  have ht : ∑ i ∈ range N, (v i).card^2 ≤ (bins F d).card := by
    let B := bins F d
    have hu : Set.MapsTo (fun p : Pair => p.1/d) (↑B : Set Pair) (↑(range N) : Set ℕ) := by
      intro p hp
      exact he (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise hu]
    refine sum_le_sum fun i _ => ?_
    rw [sq,← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨hx,hx'⟩ := mem_filter.mp hl
    obtain ⟨hy,hy'⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hx'.trans hy'.symm⟩,hx'⟩
  have hh := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℕ)) (fun i => (v i).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,card_range,mul_one] at hh
  rw [card_eq_sum_card_fiberwise he]
  exact hh.trans (Nat.mul_le_mul_left _ ht)

lemma square_base (i : ℕ) : (4^i)^2 = (16:ℕ)^i := by
  rw [← pow_mul,mul_comm,pow_mul]; norm_num

lemma bins_level (h : hot A s i) (hi : s ≤ i) (hj : j ≤ i) :
    16^j ≤ 4*16^s*(bins (fresh A s i) (16^j)).card := by
  have hf : fresh A s i ⊆ range (16^(i-j)*16^j) := by
    rw [← pow_add,Nat.sub_add_cancel hj]
    exact (fresh_sub _ _ _).trans inter_subset_right
  have hb := bins_square (by positivity : 0 < (16:ℕ)^j) hf
  have hh := Nat.pow_le_pow_left (fresh_lower h hi) 2
  rw [square_base,mul_pow,mul_pow,square_base] at hh
  have ht := hh.trans (Nat.mul_le_mul_left _ hb)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (16:ℕ)^(i-j))
  rw [← pow_add, Nat.sub_add_cancel hj]
  exact ht.trans_eq (by ring)

end Erdos749.Label
