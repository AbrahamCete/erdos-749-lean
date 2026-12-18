import Erdos749.EnvelopeLedger

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! The size of an address never enters the pair count. -/

lemma ledger_size (f : ℕ → ℕ) (hn : 2 ≤ N) :
    (ledger f N).card ≤ (2*N)^2+(f N+1)*N^(f N)*(f N)^2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add (by rw [card_product,card_range,sq]) ?_)
  refine card_biUnion_le.trans ?_
  have he (T : Finset ℕ) (ht : T ∈ drawer N (f N)) :
      (copy f T ×ˢ copy f T).card ≤ (f N)^2 := by
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp ht
    have hh : (copy f T).card ≤ f N :=
      card_image_le.trans ((mem_powersetCard.mp hu).2.le.trans
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left hh _
  refine (sum_le_sum he).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (drawer_bound hn _)

lemma volume (hn : 2 ≤ N) (s : ℕ) :
    (2*N)^2+(s+1)*N^s*s^2 ≤ N^(4*s+5) := by
  have ha : (2*N)^2 ≤ N^4 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right N hn) 2).trans_eq (by ring)
  have he : s+1 ≤ N^s := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hn s)
  have hb : (s+1)*N^s*s^2 ≤ N^(s+s+s*2) := by
    rw [pow_add,pow_add,pow_mul N s 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ he)
      (Nat.pow_le_pow_left (Nat.le_of_succ_le he) _)
  let m := 4+s+s+s*2
  have hp : 0 < N := by omega
  have hm : m+1 ≤ 4*s+5 := by unfold m; omega
  calc
    _ ≤ N^m+N^m := Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right hp (by unfold m; omega)))
      (hb.trans (Nat.pow_le_pow_right hp (by unfold m; omega)))
    _ ≤ N^(m+1) := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (N^m) hn]
    _ ≤ _ := Nat.pow_le_pow_right hp hm

def fits (D : Set ℕ) (φ : ℕ → ℕ) :=
  ∀ᶠ N in atTop, ∀ P : Finset Pair, (∀ v ∈ P, Partner.near D N v) → P.card ≤ N^(φ N)

theorem bound (hf : Monotone f) (hn : 2 ≤ N)
    (hp : ∀ v ∈ P, Partner.near (host f) N v) :
    P.card ≤ N^(4*f N+5) :=
  (card_le_card (contains hf hp)).trans ((ledger_size f hn).trans (volume hn _))

end Erdos749.Trap.Envelope
