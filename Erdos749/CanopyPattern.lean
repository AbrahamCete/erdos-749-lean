import Erdos749.CanopyCrop
import Erdos749.CanopyLists

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}

abbrev Pattern (p : ℕ) := ℕ → ℕ × Tape p

/-- An empty slot denotes a fresh lower key. An occupied one records one
earlier word having exactly that key. -/
def pattern (T : Shell c) (s : ℕ) (Y : Finset (Tape p)) (x : Tape p) : Pattern p :=
  fun j => if j ∈ fine T s then
    if h : ∃ y ∈ Y, T.row j x = T.row j y then (1,h.choose) else 0
    else 0

def blue (T : Shell c) (s : ℕ) (r : Pattern p) := (fine T s).filter fun j => r j = 0

def vacant (T : Shell c) (s : ℕ) (r : Pattern p) := (blue T s r).biUnion T.band

variable {r₀ : Pattern p}
lemma blue_iff : j ∈ blue T s r₀ ↔ j ∈ fine T s ∧ r₀ j = 0 := mem_filter

lemma blue_new (he : pattern T s Y x = r₀) (hj : j ∈ blue T s r₀) (hy : y ∈ Y) :
    T.row j x ≠ T.row j y := by
  intro hh
  have hp := congrFun he j
  have hn := blue_iff.mp hj
  rw [pattern, ite_eq_left hn.1, dite_eq_left (show ∃ y ∈ Y, T.row j x = T.row j y from
    ⟨y,hy,hh⟩), hn.2] at hp
  exact Nat.one_ne_zero (congrArg Prod.fst hp)

lemma reused (he : pattern T s Y x = r₀) (hj : j ∈ fine T s) (hn : j ∉ blue T s r₀) :
    (r₀ j).2 ∈ Y ∧ T.row j x = T.row j (r₀ j).2 := by
  have hp := congrFun he j
  rw [pattern, ite_eq_left hj] at hp
  split at hp
  next hh =>
    rw [← hp]
    exact hh.choose_spec
  next => exact (hn (blue_iff.mpr ⟨hj,hp.symm⟩)).elim

lemma patterns (T : Shell c) (s : ℕ) (Y U : Finset (Tape p)) (hm : Y.card < m) :
    (U.image (pattern T s Y)).card ≤ (m+1) ^ (c.D+3) := by
  let R : Finset (ℕ × Tape p) := insert 0 (Y.image fun y => (1,y))
  have hr : R.card ≤ m+1 :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans
      (Nat.add_le_add_right hm.le _))
  have hh : U.image (pattern T s Y) ⊆ tables (fine T s) R := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := mem_image.mp hw
    apply tables_mem.mpr
    constructor
    · intro j hj
      rw [pattern, ite_eq_left hj]
      split
      next h => exact mem_insert_of_mem (mem_image_of_mem _ h.choose_spec.1)
      next => exact mem_insert_self _ _
    · intro j hj
      exact ite_eq_right hj
  apply (card_le_card hh).trans
  rw [tables_card]
  exact (Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right (by omega) (fine_count T s))

lemma vacant_in (h : Far T S s) (r₀ : Pattern p) (hi : i ∈ vacant T s r₀) :
    anchor T S s ≤ i ∧ i < T.n := by
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp hi
  exact h.suffix (blue_iff.mp hj).1 he

lemma vacant_leaf (hl : l ∈ T.leaves) (hi : l.Hit i) (hj : l.Hit j)
    (hx : i ∈ vacant T s r₀) : j ∈ vacant T s r₀ := by
  obtain ⟨k, hk, hh⟩ := mem_biUnion.mp hx
  have he := (fine_iff.mp (blue_iff.mp hk).1).1
  exact mem_biUnion.mpr ⟨k, hk, Shell.band_whole he hl hi hh hj⟩

def updates (T S : Shell c) (s : ℕ) (r₀ : Pattern p) (t x : Tape p) :=
  S.cells s (t-x) ∪ (blue T s r₀).biUnion (fun j => T.cells j x)

lemma updated (h : Far T S s) (r₀ : Pattern p) (t x : Tape p) :
    (updates T S s r₀ t x).card = s + (vacant T s r₀).card := by
  have hd : (↑(blue T s r₀) : Set ℕ).PairwiseDisjoint T.band := by
    intro i hi j hj hne
    have hu := (fine_iff.mp (blue_iff.mp hi).1).1
    have hv := (fine_iff.mp (blue_iff.mp hj).1).1
    exact disjoint_left.mpr fun _ h1 h2 => hne (Shell.band_overlap hu hv h1 h2)
  have he : (↑(blue T s r₀) : Set ℕ).PairwiseDisjoint (fun j => T.cells j x) := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp (hd hi hj hne)
      (Shell.cells_iff.mp h1).2 (Shell.cells_iff.mp h2).2
  have hh : Disjoint (S.cells s (t-x)) ((blue T s r₀).biUnion fun j => T.cells j x) := by
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hr'
    exact (h.suffix (blue_iff.mp hj).1 (Shell.cells_iff.mp hj').2).2.not_ge
      (h.past (Shell.cells_iff.mp hr).2)
  rw [updates, card_union_of_disjoint hh, Shell.cells_card, vacant, card_biUnion he,
    card_biUnion hd]
  simp only [Shell.cells_card, Shell.band_card]

end Erdos749.Canopy
