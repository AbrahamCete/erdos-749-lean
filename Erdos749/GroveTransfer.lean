import Erdos749.GroveSelector

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Finite patterns can be replayed simultaneously at all separated
locations. The self cost and mixed bill add, even for an infinite list. -/

variable {S : Calendar} {w j V : ℕ → ℕ} {I A : Set ℕ}
    {Q : ∀ a, CardAt C a}

def unionSet (Q : ∀ a, CardAt C a) (S : Calendar) (I : Set ℕ) : Set ℕ :=
  {x | ∃ a ∈ I, x ∈ rack Q S a}

def Inside (a h t : ℕ) := 4^a ≤ t ∧ t < 4^(a+h+1)

def Copies (A : Set ℕ) (S : Calendar) (I : Set ℕ) :=
  ∀ a ∈ I, ∀ x ∈ S a, ∀ y ∈ S a, ∀ z < 4^a, z+4^a*(x+y+3) ∈ A+A

def Paid (A : Set ℕ) (I : Set ℕ) (w j V : ℕ → ℕ) (K : ℕ) :=
  ∀ t, 0 < sumRep A t → ∃ a ∈ I, Inside a (w a) t ∧
    sumRep A t ≤ K*(V a + toll a (j a))

lemma Layout.unique (h : Layout I S w j) (ha : a ∈ I) (hb : b ∈ I)
    (ht : Inside a (w a) t) (ht' : Inside b (w b) t) : a = b := by
  rcases lt_trichotomy a b with hl|he|hg
  · have := h.next _ hb _ ha hl
    have hh := ht.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : a+w a+1 ≤ b))
    exact (not_le_of_gt hh ht'.1).elim
  · assumption
  have := h.next _ ha _ hb hg
  have hh := ht'.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : b+w b+1 ≤ a))
  exact (not_le_of_gt hh ht.1).elim

lemma Layout.caught (h : Layout I S w j) (ha : a ∈ I) (hb : b ∈ I) (hl : b ≤ a)
    (hx : x ∈ rack Q S a) (hy : y ∈ rack Q S b) (he : x+y=t) :
    Inside a (w a) t ∧ (x,y) ∈ solutions (rack Q S a) (rack Q S a ∪ archive Q S I a) t := by
  obtain ⟨hl',hu⟩ := extent (h.span a ha) hx
  have hy' : y ∈ rack Q S a ∪ archive Q S I a ∧ y < 4^(a+w a) := by
    rcases hl.eq_or_lt with rfl|hl
    · exact ⟨mem_union_left _ hy,(extent (h.span _ hb) hy).2⟩
    have hv : y ∈ archive Q S I a := mem_biUnion.mpr ⟨_,mem_prior.mpr ⟨hl,hb⟩,hy⟩
    exact ⟨mem_union_right _ hv,(h.past ha hv).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩
  refine ⟨⟨by omega,?_⟩,mem_solutions.mpr ⟨⟨hx,hy'.1⟩,he⟩⟩
  rw [pow_succ]
  omega

lemma Layout.outer (h : Layout I S w j) (ht : 0 < sumRep (unionSet Q S I) t) :
    ∃ a ∈ I, Inside a (w a) t ∧ sumRep (unionSet Q S I) t ≤
      2*ways (rack Q S a) (rack Q S a ∪ archive Q S I a) t := by
  have hh : ∃ a ∈ I, Inside a (w a) t := by
    obtain ⟨x,⟨a,ha,hx⟩,y,⟨b,hb,hy⟩,he⟩ := Set.mem_add.mp (sumRep_pos.mp ht)
    rcases le_total b a with hl|hl
    · exact ⟨a,ha,(h.caught ha hb hl hx hy he).1⟩
    exact ⟨b,hb,(h.caught hb ha hl hy hx ((add_comm ..).trans he)).1⟩
  obtain ⟨a,ha,hin⟩ := hh
  let Z := solutions (rack Q S a) (rack Q S a ∪ archive Q S I a) t
  refine ⟨a,ha,hin,?_⟩
  rw [sumRep_eq,two_mul]
  refine (card_le_card (t:=Z ∪ Z.image Prod.swap) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  rintro ⟨x,y⟩ hz
  obtain ⟨he,⟨i,hi,hx⟩,⟨k,hk,hy⟩⟩ := mem_filter.mp hz
  have he : x+y=t := mem_antidiagonal.mp he
  rcases le_total k i with hl|hl
  · obtain ⟨hi',hz'⟩ := h.caught hi hk hl hx hy he
    obtain rfl := h.unique ha hi hin hi'
    exact mem_union_left _ hz'
  obtain ⟨hk',hz'⟩ := h.caught hk hi hl hy hx ((add_comm ..).trans he)
  obtain rfl := h.unique ha hk hin hk'
  exact mem_union_right _ (mem_image.mpr ⟨_,hz',rfl⟩)

def fee (C : ℕ) := 8*C + 138*(C*reserve C)

theorem replay (hs : Supply C) (h : Layout I S w j) (hv : ∀ a ∈ I, ∀ t, ways (S a) (S a) t ≤ V a) :
    ∃ A, Copies A S I ∧ Paid A I w j V (fee C) := by
  obtain ⟨Q,hQ⟩ := selectors h hs
  refine ⟨unionSet Q S I,?_,?_⟩
  · intro a ha x hx y hy z hz
    obtain ⟨u,hu,v,hv,he⟩ := fill (Q a).property hx hy hz
    exact Set.mem_add.mpr ⟨u,⟨a,ha,hu⟩,v,⟨a,ha,hv⟩,he⟩
  intro t ht
  obtain ⟨a,ha,hin,hc⟩ := h.outer ht
  refine ⟨a,ha,hin,hc.trans ?_⟩
  have h₁ := same (Q a).property (hv a ha) t
  have h₂ := crossing_low
    (fun y hy => (h.past ha hy).trans_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 68)))
    (hQ a ha) (pair (S a)) (fun _ => 0) t
  apply (Nat.mul_le_mul_left 2 ((ways_union ..).trans (Nat.add_le_add h₁ h₂))).trans
  calc
    _ = 8*C*V a + 138*(C*reserve C)*toll a (j a) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
        (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem transfer :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {I S w j V}, Layout I S w j →
      (∀ a ∈ I, ∀ t, ways (S a) (S a) t ≤ V a) →
      ∃ A, Copies A S I ∧ Paid A I w j V K := by
  obtain ⟨C,h⟩ := Larch.supply
  exact ⟨fee C,by have := h.pos; unfold fee; omega,replay h⟩

end Erdos749.Grove
