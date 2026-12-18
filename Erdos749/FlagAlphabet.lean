import Erdos749.FlagFootprint

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Lift

lemma scatter_gap [Fact p.Prime] (a : ZMod p) (hx : i ∈ scatter a 0)
    (hy : j ∈ scatter a 0) (hij : i < j) : i+p ≤ j := by
  by_contra! h
  have hu := scatter_cross (F := range p) (N := p) (Subset.refl _) le_rfl a (j+2*p)
  apply (not_lt_of_ge hu)
  have he (x : ℕ) (h : x ∈ scatter a 0) : x+2*p ∈ scatter a p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa only [mul_zero,add_zero] using
      (show x+2*p ∈ scatter a p from mem_image_of_mem _ hx)
  exact one_lt_card.mpr ⟨(0,j+2*p),
    mem_solutions.mpr ⟨⟨mem_range.mpr (by omega),he _ hy⟩,zero_add _⟩,
    (j-i,i+2*p),mem_solutions.mpr ⟨⟨mem_range.mpr (by omega),he _ hx⟩,by omega⟩,
    by simp; omega⟩

def root (L : ℕ) := 16*L
def alphabetExp (k : ℕ) := 3^k+1
def radixExp (k : ℕ) := 2*3^k
def radix (k L : ℕ) := root L ^ radixExp k

theorem alphabet (k : ℕ) (hl : 1 < L) :
    ∃ V : Finset ℕ, Alphabet V (radix k L) L ∧ 0 < V.card ∧
       2*radix k L*L ≤ root L ^ alphabetExp k * V.card := by
  let R := root L ^ (3^k)
  have ht : 16*L ≤ R := Nat.le_self_pow (by positivity) _
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (R/4) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := slopes_exist (by omega : 7 < p)
  obtain ⟨a,ha,_⟩ := S.cover 0 0
  have he : radix k L = R^2 := by rw [radix,radixExp,mul_comm 2,pow_mul]
  refine ⟨scatter a 0,⟨?_,?_,ways_translates (trace_bound (S.regular a ha a ha)) _ _⟩,?_,?_⟩
  · intro x hx
    have hh := (scatter_range a hx).2
    rw [he]
    nlinarith [Nat.pow_le_pow_left (by omega : 2*p ≤ R) 2]
  · intro x hx y hy hxy
    have := scatter_gap a hx hy hxy
    omega
  · rw [scatter_card]
    omega
  · rw [scatter_card,he,alphabetExp,pow_succ]
    change 2*R^2*L ≤ R*(16*L)*p
    nlinarith only [Nat.mul_le_mul_right (R*L) (by omega : R ≤ 8*p)]

end Erdos749.Trap.Flag
