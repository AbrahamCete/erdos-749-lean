import Erdos749.KeelPin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

open Jetty (scales scales_size)

def Appears (F : Fleet) (W : Zone) (y : ℕ) :=
  ∃ l ∈ W.members, y ∈ shell (state F l)

lemma load (hn : Mature n) (hF : earlier L F n)
    (ht : Good n W) {w : Word (lane n).width}
    (hy : ∀ y ∈ Y, Appears F W y)
    (hw : ∀ y ∈ Y, (lane n).front y = w) (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 36992*L*W.turn := by
  let G (l : ℕ) := Y.filter fun y => l ∈ W.members ∧ y ∈ shell (state F l)
  have he : Y.card ≤ (scales n w).card * (544*L*W.turn) := by
    apply by_bound Y _ _ G
    · intro y h
      obtain ⟨l,hl,he⟩ := hy _ h
      refine ⟨l,?_,mem_filter.mpr ⟨h,hl,he⟩⟩
      rw [← hw y h]
      exact scales_mem (ht.near l hl) he
    intro l _
    rcases (G l).eq_empty_or_nonempty with h|⟨y,h⟩
    · rw [h,card_empty];exact Nat.zero_le _
    have hl := (mem_filter.mp h).2.1
    have hh := (ht.near l hl)
    apply le_trans _ (Nat.mul_le_mul_left _ (ht.roll l hl))
    exact narrow_count hn hh (hF _ hh.2) (fun _ hx => (mem_filter.mp hx).2.2)
      (fun _ hx => hw _ (mem_filter.mp hx).1) (fun _ hx => hv _ (mem_filter.mp hx).1)
  apply he.trans
  apply (Nat.mul_le_mul_right _ (scales_size n w)).trans
  exact le_of_eq (by ring)

def traffic (F : Fleet) (P : Plate n) (W : Zone) (z : Word n) :=
  ((W.members).biUnion fun l => shell (state F l)).filter
    (fun y : ℕ => z-y ∈ store P)

def single (F : Fleet) (P : Plate n) (W : Zone) (z : Word n) (i : Mark n) :=
  (traffic F P W z).filter fun y : ℕ => z-y ∈ launch P i

lemma single_old {i : Mark n} (h : y ∈ single F P W z i) : Appears F W y :=
  mem_biUnion.mp (mem_filter.mp (mem_filter.mp h).1).1

lemma traffic_size (F : Fleet) (P : Plate n) (W : Zone) (z : Word n) :
    (traffic F P W z).card ≤ ∑ i, (single F P W z i).card := by
  apply by_cover
  intro y hy
  obtain ⟨i,hi⟩ := store_mem.mp (mem_filter.mp hy).2
  exact ⟨i,mem_univ _,mem_filter.mpr ⟨hy,hi⟩⟩

lemma single_size (hn : Mature n) (hF : earlier L F n)
    (ht : Good n W) (i : Mark n) {T : Finset (Word (lane n).width)}
    (hw : ∀ y ∈ single F P W z i, (lane n).front y ∈ T) :
    (single F P W z i).card ≤ T.card * (36992*L*W.turn) := by
  apply count_rows _ _ _ hw
  intro w _
  exact load (V := z) (iₙ := i) hn hF ht
    (fun _ h => single_old (mem_cell.mp h).1) (fun _ h => (mem_cell.mp h).2)
    (fun _ h => agrees_of (P := P) (mem_filter.mp (mem_cell.mp h).1).2)

end Erdos749.Keel
