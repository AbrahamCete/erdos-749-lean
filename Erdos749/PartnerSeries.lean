import Erdos749.PartnerBlock

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {W : Finset (Set ℕ)}
variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! Doubling the mixed weight costs at most two to the mixed cap.
There is just enough slack from the extra power in the fee budget. -/

structure data (W : Finset (Set ℕ)) (g p c d : ℕ) : Prop where
  positive : 0 < g
  pairs : ∀ D ∈ W, economy D p d
  localSize : ∀ D ∈ W, sparse D c

def mass (g i : ℕ) := (2^i)^(2*g)
def size (g l i : ℕ) := length l (2^i) (mass g i)
def base (l i : ℕ) := l*2^i

lemma mass_next (hg : 0 < g) (i : ℕ) : 2*mass g i ≤ mass g (i+1) := by
  unfold mass
  rw [pow_succ 2 i,mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : 2*g ≠ 0) 2)

lemma size_next (hg : 0 < g) (l i : ℕ) : 2*size g l i ≤ size g l (i+1) := by
  unfold size length
  refine le_trans (b := l*(l*2^(i+1))*mass g i) (le_of_eq ?_)
    (Nat.mul_le_mul_left _ (by have := mass_next hg i; omega))
  rw [pow_succ]
  ring

lemma base_pos (c d p i : ℕ) : 0 < base (factor c d p) i := by
  unfold base factor
  positivity

lemma base_next (l i : ℕ) : base l (i+1) = 2*base l i := by
  unfold base
  rw [pow_succ]
  ring

def stretch (W : Finset (Set ℕ)) (c d p : ℕ) :=
  factor (W.card*c) (W.card*d) p

def arrived (W : Finset (Set ℕ)) (F : Finset ℕ) (g p c d i : ℕ) :=
  done W F g (price g p) (base (stretch W c d p) i) (mass g i) (size g (stretch W c d p) i)

variable (h : data W g p c d)

include h in
lemma first : ∃ G : Finset ℕ, arrived W G g p c d 0 :=
  initial (format h.positive (by decide : 0 < 2^0) p (W.card*c) (W.card*d)) h.pairs h.localSize
    (by unfold mass; positivity) (base_pos _ _ p 0)

include h in
lemma more (hf : arrived W F g p c d i) :
    ∃ G : Finset ℕ, F ⊆ G ∧
      (∀ x ∈ G, x < size g (stretch W c d p) (i+1)^2 → x ∈ F) ∧
      arrived W G g p c d (i+1) := by
  have hh : room p (W.card*c) (W.card*d) g (price g p) (100*(2^(i+1))^2) (base (stretch W c d p) (i+1))
      (mass g (i+1)) (size g (stretch W c d p) (i+1)) :=
    format h.positive (by positivity : 0 < 2^(i+1)) p (W.card*c) (W.card*d)
  rw [base_next] at hh
  unfold arrived
  rw [base_next]
  exact advance hh h.pairs h.localSize (base_pos _ _ _ _)
    (by unfold mass; positivity) (mass_next h.positive i) (size_next h.positive _ _) hf

def stage (h : data W g p c d) :
    (i : ℕ) → {F : Finset ℕ // arrived W F g p c d i}
  | 0 => ⟨(first h).choose,(first h).choose_spec⟩
  | i+1 =>
    let hu := more h (stage h i).property
    ⟨hu.choose,hu.choose_spec.2.2⟩

def pieces (i : ℕ) := (stage h i).val

lemma increasing : Monotone (pieces h) :=
  monotone_nat_of_le_succ (fun i => (more h (stage h i).property).choose_spec.1)

end Erdos749.Trap.Partner
