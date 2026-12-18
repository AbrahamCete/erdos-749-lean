import Erdos749.TrapRate

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {α : Type} [Fintype α] {t : α → ℕ} {P : α → Finset ℕ}

/-!
A finite family of short pieces may use a Sidon set of addresses.
Every target sees one unordered address pair, including possible
self-pairs. The initial address is reserved for the old history.
-/

def address (b i : ℕ) := i + 2*b*i^2

lemma address_sidon {x y z w : ℕ} (hx : x < b) (hy : y < b) (hz : z < b) (hw : w < b)
    (he : address b x + address b y = address b z + address b w) :
    x = z ∨ x = w := by
  have hh : x+y+2*b*(x^2+y^2) = z+w+2*b*(z^2+w^2) := by
    unfold address at he
    linear_combination he
  have ht := congrArg (· % (2*b)) hh
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x+y < 2*b),
    Nat.mod_eq_of_lt (by omega : z+w < 2*b)] at ht
  rw [ht] at hh
  have hu := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*b) (Nat.add_left_cancel hh)
  have he' : (x:ℤ)+y=z+w := by exact_mod_cast ht
  have hv : (x:ℤ)^2+y^2=z^2+w^2 := by exact_mod_cast hu
  have hc : ((x:ℤ)-z)*(x-w) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
    linear_combination hv + ((x:ℤ)-y-z-w)*he'
  rcases mul_eq_zero.mp hc with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

def situated (P : α → Finset ℕ) (H : ℕ) (t : α → ℕ) :=
  ∀ i, ∀ x ∈ P i, (2*H+1)*t i ≤ x ∧ x ≤ (2*H+1)*t i+H

def unique (t : α → ℕ) :=
  ∀ x y z w, t x + t y = t z + t w → (x=z ∧ y=w) ∨ (x=w ∧ y=z)

def warehouse (P : α → Finset ℕ) := univ.biUnion P

omit [Fintype α] in
lemma origin_eq (hs : situated P H t) {i j : α} {x y : ℕ} (hx : x ∈ P i) (hy : y ∈ P j)
    (he : x+y=n) : n/(2*H+1) = t i+t j := by
  have := hs i x hx
  have := hs j y hy
  have hl : (t i+t j)*(2*H+1) ≤ n := by
    rw [mul_comm,mul_add]
    omega
  have hu : n < (t i+t j + 1)*(2*H+1) := by
    rw [mul_comm,mul_add,mul_add,mul_one]
    omega
  exact Nat.div_eq_of_lt_le hl hu

lemma warehouse_cap (hs : situated P H t) (ht : unique t) (hc : 4 ≤ c)
    (hp : ∀ i n, ways (P i) (P i) n ≤ c) (hm : ∀ i j, i ≠ j → ∀ n, ways (P i) (P j) n ≤ 2)
    (n : ℕ) : ways (warehouse P) (warehouse P) n ≤ c := by
  let X := solutions (warehouse P) (warehouse P) n
  have locate (z : Pair) (hz : z ∈ X) :
      ∃ i j, n/(2*H+1)=t i+t j ∧ z ∈ solutions (P i) (P j) n := by
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact ⟨i,j,origin_eq hs hi hj he,mem_solutions.mpr ⟨⟨hi,hj⟩,he⟩⟩
  change X.card ≤ c
  by_cases hn : X.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨i,j,hij,_⟩ := locate z hz
    have hu : X ⊆ solutions (P i) (P j) n ∪ solutions (P j) (P i) n := by
      intro p h
      obtain ⟨u,v,hh,hp⟩ := locate p h
      rcases ht u v i j (hh.symm.trans hij) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp
    by_cases h : i = j
    · subst j
      rw [union_idempotent] at hu
      exact (card_le_card hu).trans (hp i n)
    · exact (card_le_card hu).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (hm i j h n) (hm j i (Ne.symm h) n)).trans hc))
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos749.Trap
