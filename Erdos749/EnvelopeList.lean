import Erdos749.PartnerPositive

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! A sparse catalogue. Pairs of the same small gap must only
occur in patterns of bounded complexity. The function f controls
how slowly that complexity is allowed to increase. -/

def allowed (f : ℕ → ℕ) (T : Finset ℕ) :=
  pattern reserved T ∧
    ∀ x ∈ T, ∀ y ∈ T, x < y → T ⊆ range ((y-x)^(f (y-x)/T.card)) ∧ T.card ≤ f (y-x)

def listed (f : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  if h : ∃ T : Finset ℕ, allowed f T ∧ Encodable.encode T = i then h.choose else ∅

lemma listed_ok (f : ℕ → ℕ) (i : ℕ) : allowed f (listed f i) := by
  unfold listed
  split
  next h => exact h.choose_spec.1
  next => simp [allowed,pattern,falling,clean]

lemma index (h : (listed f i).Nonempty) : Encodable.encode (listed f i) = i := by
  unfold listed at h ⊢
  split
  next hh => exact hh.choose_spec.2
  next hh => simp [hh] at h

lemma found (ht : allowed f T) : listed f (Encodable.encode T) = T := by
  have hh : ∃ U : Finset ℕ, allowed f U ∧ Encodable.encode U = Encodable.encode T :=
    ⟨T,ht,rfl⟩
  rw [listed,dite_eq_left hh]
  exact Encodable.encode_injective hh.choose_spec.2

def drawer (N s : ℕ) : Finset (Finset ℕ) :=
  (range (s+1)).biUnion fun i => powersetCard i (range (N^(s/i)))

lemma drawer_mem (hf : Monotone f) (ht : allowed f T) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x < y) (hn : y < x+N) : T ∈ drawer N (f N) := by
  obtain ⟨h₁,h₂⟩ := ht.2 x hx y hy hxy
  have hu : y-x ≤ N := by omega
  have hl := (Nat.pow_le_pow_left hu (f (y-x)/T.card)).trans
    (Nat.pow_le_pow_right (by omega : 0 < N) (Nat.div_le_div_right (hf hu)))
  exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le (h₂.trans (hf hu))),
    mem_powersetCard.mpr ⟨h₁.trans (range_mono hl),rfl⟩⟩

lemma drawer_bound (hn : 2 ≤ N) (s : ℕ) :
    (drawer N s).card ≤ (s+1)*N^s := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s+1), N^s := by
      refine sum_le_sum fun i _ => ?_
      rw [card_powersetCard,card_range]
      refine (Nat.choose_le_pow _ _).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self s i)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

end Erdos749.Trap.Envelope
