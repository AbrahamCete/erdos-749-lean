import Erdos749.TrapBaire

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Lift
variable {p : ℕ} [Fact p.Prime] {L : Slopes p}

/-!
Any positive solution survives *arbitrary finite prescribed history*
at uniform precision-dependent cost. The tail is an infinite mixed
radix lift, with an independent choice of wrap for each residue.
-/

def tail (L : Slopes p) (A : Set ℕ) :=
  {x : ℕ | x % modulus p ∈ digit L ∧ ∃ a ∈ A, x / modulus p = a+1}

def extend (F : Finset ℕ) (L : Slopes p) (A : Set ℕ) : Set ℕ := (F : Set ℕ) ∪ tail L A

lemma on_tail (ha : a ∈ A) (hr : r ∈ digit L) :
    r + modulus p * (a+1) ∈ tail L A := by
  have hh := mem_range.mp (digit_range L hr)
  exact ⟨by rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh],
    a,ha,by rw [Nat.add_mul_div_left _ _ mod_pos,Nat.div_eq_of_lt hh,zero_add]⟩

lemma tail_large (hx : n ∈ tail L A) : modulus p ≤ n := by
  obtain ⟨a,_,ha⟩ := hx.2
  exact (Nat.le_div_iff_mul_le mod_pos).mp (by omega : 1 ≤ n / modulus p)
    |>.trans' (one_mul _).symm.le

lemma extend_freeze (hf : F ⊆ range N) (hn : N ≤ p) :
    box (extend F L A) N = F := by
  ext x
  rw [mem_box]
  constructor
  · intro hx
    rcases hx.2 with h|h
    · exact h
    · have := tail_large h
      have := le_mod (p := p)
      omega
  · exact fun h => ⟨mem_range.mp (hf h),Or.inl h⟩

def part (L : Slopes p) (A : Set ℕ) (m : ℕ) :=
  inflate L (translate (box A m) 1)

lemma truncated (F : Finset ℕ) (L : Slopes p) (A : Set ℕ) (m : ℕ) :
    box (extend F L A) m ⊆ F ∪ part L A m := by
  intro x hx
  obtain ⟨ht,hx⟩ := mem_box.mp hx
  rcases hx with hx|⟨hr,a,ha,he⟩
  · exact mem_union_left _ hx
  · have := Nat.div_le_self x (modulus p)
    exact mem_union_right _ (mem_inflate.mpr ⟨hr,
      mem_image.mpr ⟨a,mem_box.mpr ⟨by omega,ha⟩,he.symm⟩⟩)

lemma part_large (hx : n ∈ part L A M) : modulus p ≤ n := by
  obtain ⟨a,ha,he⟩ := mem_image.mp (mem_inflate.mp hx).2
  exact tail_large (A := A) (L := L) ⟨(mem_inflate.mp hx).1,a,(mem_box.mp ha).2,he.symm⟩

theorem extend_cap (hf : F ⊆ range N) (hn : N ≤ p) (hc : 144*k+48 ≤ c)
    (hu : ∀ n, ways F F n ≤ c) (ha : ∀ n, sumRep A n ≤ k) (n : ℕ) :
    sumRep (extend F L A) n ≤ c := by
  rw [← self]
  have hp (m : ℕ) : ways (box A (n+1)) (box A (n+1)) m ≤ k := by
    have hh : compatible A A k := fun i => (self _ _).le.trans (ha i)
    have he : (box A (n+1) : Set ℕ) ⊆ A := fun _ h => (mem_box.mp h).2
    exact (hh.mono he he).finite m
  have ht := ways_translates hp 1 1
  have hh : ∀ x ∈ part L A (n+1), 2*N ≤ x := fun _ hx =>
    (Nat.mul_le_mul_left 2 hn).trans ((le_mod (p := p)).trans (part_large hx))
  refine (ways_mono (truncated _ _ _ _) (truncated _ _ _ _) _).trans ?_
  exact ways_separated hc hf hh hu (inflate_bound L ht)
    (mixed_bound (hf.trans (range_mono (by omega : N ≤ 2*p))) L _) n

end Erdos749.Trap
