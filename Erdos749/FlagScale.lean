import Erdos749.FlagBook

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The exponents depend only on the responder's cap and the tuning index m. -/

def span (k m : ℕ) := extent (alphabetExp m) (radixExp m) k
def depth (k m : ℕ) := Projection.cost (alphabetExp m) (radixExp m) k
def height (k m L : ℕ) := root L ^ span k m
def minimum (k m L : ℕ) := 3^k * root L ^ depth k m
def horizon (k m L : ℕ) := height k m L ^ (8*L)

theorem gap (k : ℕ) : 2*depth k k < span k k := critical_gap k

lemma tall (k m L : ℕ) : 16*L ≤ height k m L :=
  Nat.le_self_pow (by unfold span extent radixExp alphabetExp; positivity : span k m ≠ 0) _

lemma includes (hv : Alphabet V (radix m L) L) (hl : 1 < L) (hm : 0 < V.card)
    (hb : 2*radix m L*L ≤ root L ^ alphabetExp m * V.card)
    (hf : F ⊆ range (height k m L)) (hc : Cap F k) (hh : minimum k m L < F.card) :
    ∃ T ∈ catalog V (radix m L) (height k m L) L, T ⊆ F := by
  obtain ⟨T,ht,hu,he⟩ := wide (e := 1) (α := alphabetExp m) (β := radixExp m)
    hv (by unfold root; omega) hm hb (by simpa only [mul_one,height,span] using hf) hc
    (by simpa only [mul_one,minimum,depth] using hh)
  exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans hf,he⟩,hu⟩,ht⟩

end Erdos749.Trap.Flag
