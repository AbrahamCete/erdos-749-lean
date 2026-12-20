import Erdos749.JettyPool

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def Unroll (n a b D : ℕ) := ∀ l ∈ indices n a b, clash n l ≤ D

def Appears (F : Fleet K) (n a b y : ℕ) :=
  ∃ l ∈ indices n a b, y ∈ shell (state F l)

lemma load (hn : Mature n) (hF : earlier L F n)
    (ht : Unroll n a b d) {w : Word (lane n).width}
    (hy : ∀ y ∈ Y, Appears F n a b y)
    (hw : ∀ y ∈ Y, (lane n).front y = w) (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ 36992*L*d := by
  let G (l : ℕ) := Y.filter fun y => l ∈ indices n a b ∧ y ∈ shell (state F l)
  have he : Y.card ≤ (scales n w).card * (544*L*d) := by
    apply by_bound Y _ _ G
    · intro y h
      obtain ⟨l,hl,he⟩ := hy _ h
      refine ⟨l,?_,mem_filter.mpr ⟨h,hl,he⟩⟩
      rw [← hw y h]
      exact scales_mem (index_mem.mp hl).1 he
    intro l _
    rcases (G l).eq_empty_or_nonempty with h|⟨y,h⟩
    · rw [h,card_empty];exact Nat.zero_le _
    have hl := (mem_filter.mp h).2.1
    have hh := (index_mem.mp hl).1
    apply le_trans _ (Nat.mul_le_mul_left _ (ht l hl))
    exact narrow_count hn hh (hF _ hh.2) (fun _ hx => (mem_filter.mp hx).2.2)
      (fun _ hx => hw _ (mem_filter.mp hx).1) (fun _ hx => hv _ (mem_filter.mp hx).1)
  apply he.trans
  apply (Nat.mul_le_mul_right _ (scales_size n w)).trans
  exact le_of_eq (by ring)

def traffic (F : Fleet K) (P : Shell n k) (a b : ℕ) (z : Word n) :=
  ((indices n a b).biUnion fun l => shell (state F l)).filter
    (fun y : ℕ => z-y ∈ P.store (fabric n))

def single (F : Fleet K) (P : Shell n k) (a b : ℕ) (z : Word n) (i : Tags k) :=
  (traffic F P a b z).filter fun y : ℕ => z-y ∈ P.layer (fabric n) i

lemma single_old {i : Tags k} (h : y ∈ single F P a b z i) : Appears F n a b y :=
  mem_biUnion.mp (mem_filter.mp (mem_filter.mp h).1).1

lemma traffic_size (F : Fleet K) (P : Shell n k) (a b : ℕ) (z : Word n) :
    (traffic F P a b z).card ≤ ∑ i, (single F P a b z i).card := by
  apply by_cover
  intro y hy
  obtain ⟨i,hi⟩ := (P.store_mem _).mp (mem_filter.mp hy).2
  exact ⟨i,mem_univ _,mem_filter.mpr ⟨hy,hi⟩⟩

lemma single_size (hn : Mature n) (hF : earlier L F n)
    (ht : Unroll n a b d) (i : Tags k) {W : Finset (Word (lane n).width)}
    (hw : ∀ y ∈ single F P a b z i, (lane n).front y ∈ W) :
    (single F P a b z i).card ≤ W.card * (36992*L*d) := by
  apply count_rows _ _ _ hw
  intro w _
  exact load (V := z-P.φ i) (u := i.1) hn hF ht
    (fun _ h => single_old (mem_cell.mp h).1) (fun _ h => (mem_cell.mp h).2)
    (fun _ h => agrees_of (raw_link (mem_filter.mp (mem_cell.mp h).1).2))

end Erdos749.Jetty
