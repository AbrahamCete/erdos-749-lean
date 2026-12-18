import Erdos749.FlagReflect

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

def catalog (V : Finset ℕ) (q H L : ℕ) :=
  (powersetCard (L+1) (range H)).filter (selected V q)

lemma fits (V : Finset ℕ) (q H L : ℕ) : Layout.fits (catalog V q H L) H :=
  fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).1

lemma size (V : Finset ℕ) (q : ℕ) (hh : 16 ≤ H) :
    Layout.limit (catalog V q H L) ≤ H ^ (L+2) := by
  have ht : (catalog V q H L).card ≤ H ^ (L+1) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard,card_range]
    exact Nat.choose_le_pow _ _
  have hh' : 0 < H ^ (L+1) := Nat.pow_pos (by omega)
  rw [Layout.limit,pow_succ _ (L+1)]
  refine le_trans (b := H ^ (L+1) * 2) (by omega) ?_
  exact Nat.mul_le_mul_left _ (by omega)

lemma locate (hl : 1 < L) (hh : 16 ≤ H) (i : Option (Layout.Item (catalog V q H L))) :
    Layout.start H i + H < H^(8*L) := by
  refine (Layout.bound (by omega) (size V q hh) i).trans_le ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show 16 ≤ H by omega))).trans ?_
  rw [← sq,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega : 2+(L+2)*3 ≤ 8*L)

lemma packed (hv : Alphabet V q M) (hq : 0 < q) (hh : M ≤ H)
    (hf : F ⊆ range M) (hc : 4 ≤ c) (hd : ∀ n, ways F F n ≤ c) :
    ∀ n, ways (Layout.vault F H (catalog V q H L))
      (Layout.vault F H (catalog V q H L)) n ≤ c := by
  have ht (T : Layout.Item (catalog V q H L)) : selected V q T.val :=
    (mem_filter.mp T.property).2
  have hs (T : Layout.Item (catalog V q H L)) (x) (hx : x ∈ T.val) :
      x ≤ Layout.center H T :=
    (Layout.realizes F (fits V q H L) T hx).1
  apply Layout.cap (fits V q H L) (hf.trans (range_mono hh)) hc hd
  · intro T
    exact against_old (ht T) hv hq hf (hs T)
  · intro T U
    exact against_new (ht T) (ht U) hv hq (hs T) (hs U)

/-- The arithmetic test is independent of the way a responder is
known to contain one of the catalogued slices. -/
theorem install (hv : Alphabet V q M) (hq : 0 < q) (hl : 1 < L)
    (hh : 16 ≤ H) (hu : M ≤ H) (hf : F ⊆ range M) (hc : 4 ≤ c)
    (hd : ∀ n, ways F F n ≤ c) :
    ∃ G : Finset ℕ, G ⊆ range (H^(8*L)) ∧ G ∩ range M = F ∧
      (∀ n, ways G G n ≤ c) ∧ ∀ T ∈ catalog V q H L, ∀ B : Set ℕ, ∀ u : ℕ,
      (∀ x ∈ T, u+x ∈ B) → ∃ n : ℕ, u+H ≤ n ∧ n < u+H^(8*L) ∧ L < mixed G B n := by
  let G := Layout.vault F H (catalog V q H L)
  refine ⟨G,?_,Layout.freeze (fits V q H L) hf hu,packed hv hq hu hf hc hd,?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have hg := Layout.located (fits V q H L) (hf.trans (range_mono hu))
    exact mem_range.mpr ((hg _ _ hi).2.trans_lt (locate hl hh i))
  · intro T ht B u hb
    let Y : Layout.Item (catalog V q H L) := ⟨T,ht⟩
    let n := Layout.center H Y
    have h₁ : H ≤ n := Nat.le_add_left _ _
    have h₂ : n < H^(8*L) := locate hl hh (some Y)
    have h₃ : T.card = L+1 := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    have h₄ (x) (hx : x ∈ T) : x ≤ n ∧ n-x ∈ (G : Set ℕ) :=
      Layout.realizes F (fits V q H L) Y hx
    exact ⟨u+n,by omega,by omega,(by omega : L < T.card).trans_le (mixed_at hb h₄)⟩

end Erdos749.Trap.Flag
