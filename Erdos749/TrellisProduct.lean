import Erdos749.TrellisSpread

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {A B V : Type} [AddCommGroup B] {D E : Finset A} {S T : Finset B}
  {w w' : A → B} {a : A} {b : B}

def shift (w : A → B) : (A × B) ↪ (A × B) where
  toFun x := (x.1, x.2 + w x.1)
  inj' := by
    rintro ⟨x,y⟩ ⟨z,t⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    simp_all

def attachRows (D : Finset A) (T : Finset B) (w : A → B) : Finset (A × B) :=
  (D ×ˢ T).map (shift w)

@[simp] lemma rows_card :
    (attachRows D T w).card = D.card * T.card := by
  rw [attachRows, card_map, card_product]

@[simp] lemma in_rows :
    (a,b) ∈ attachRows D T w ↔ a ∈ D ∧ b - w a ∈ T := by
  rw [attachRows, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, hxy, he⟩
    change (x,y + w x) = (a,b) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simpa using hxy
  · rintro ⟨ha,hb⟩
    exact ⟨(a,b - w a), mem_product.mpr ⟨ha,hb⟩, by
      change (a,b-w a+w a) = (a,b)
      simp⟩

def meet [Sub V] (s t : Finset V) (z : V) := s.filter fun x => z - x ∈ t

@[simp] lemma mem_meet [Sub V] {s t : Finset V} {z x : V} :
    x ∈ meet s t z ↔ x ∈ s ∧ z - x ∈ t := by simp [meet]

def mixed [Sub V] (s t : Finset V) (z : V) := (meet s t z).card

def Bound [Sub V] (s t : Finset V) (k : ℕ) : Prop := ∀ z, mixed s t z ≤ k

lemma count_rows [Fintype A] (Y : Finset V) (F : V → A) (u : Finset A)
    (hu : ∀ x ∈ Y, F x ∈ u) {k : ℕ}
    (hk : ∀ a ∈ u, (cell Y F a).card ≤ k) :
    Y.card ≤ u.card * k := by
  have he : Y.card = ∑ a ∈ u, (cell Y F a).card :=
    card_eq_sum_card_fiberwise hu
  rw [he]
  simpa using sum_le_sum hk

variable [AddCommGroup A]

lemma Bound.rows [Fintype A] {k l : ℕ} (h : Bound D E k) (h' : Bound S T l)
    (w w' : A → B) :
    Bound (attachRows D S w) (attachRows E T w') (k*l) := by
  rintro ⟨x,y⟩
  let Y := meet (attachRows D S w) (attachRows E T w') (x,y)
  let u := meet D E x
  change Y.card ≤ k*l
  have hu : u.card ≤ k := h x
  refine le_trans (count_rows (k := l) Y Prod.fst u ?_ ?_) (Nat.mul_le_mul_right l hu)
  · rintro ⟨a,b⟩ hz
    obtain ⟨hs,ht⟩ := mem_meet.mp hz
    exact mem_meet.mpr ⟨(in_rows.mp hs).1,
      (in_rows.mp (show (x-a,y-b) ∈ _ from ht)).1⟩
  · intro a _
    let F (z : A × B) := z.2 - w a
    refine le_trans ?_ (h' (y-w a-w' (x-a)))
    apply card_le_card_of_injOn F
    · rintro ⟨c,b⟩ hz
      obtain ⟨hy,hc⟩ := mem_cell.mp hz
      change c = a at hc
      subst c
      obtain ⟨hs,ht⟩ := mem_meet.mp hy
      refine mem_meet.mpr ⟨(in_rows.mp hs).2, ?_⟩
      change y-w a-w' (x-a)-(b-w a) ∈ T
      rw [show y-w a-w' (x-a)-(b-w a) = y-b-w' (x-a) by abel]
      exact (in_rows.mp (show (x-a,y-b) ∈ _ from ht)).2
    · intro z hz z' hz' he
      exact Prod.ext ((mem_cell.mp hz).2.trans (mem_cell.mp hz').2.symm)
        (sub_left_inj.mp he)

end Erdos749.Trellis
