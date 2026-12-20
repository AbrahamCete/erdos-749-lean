import Erdos749.JettyCommon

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

def agrees (u : Bool) (V : Word n) (y : ℕ) :=
  (lane n).body (V-y).val ∈ fabric n u

lemma agrees_of {α : Tags k} (h : V-y ∈ P.raw (fabric n) α) : agrees α.1 V y :=
  ((lane n).mem_deck.mp h).2

lemma sum_val (V : Word n) (y : ℕ) :
    ((V-y).val:Word n) + y = (V.val:Word n) := by simp

lemma unique_residue (D : Lane l) (a : ℕ)
    (hL : (x:Word a) = (y:Word a)) (hF : D.front x = D.front y)
    (hM : Splice.cut a D.b x = Splice.cut a D.b y) : (x:Word l) = (y:Word l) := by
  apply cast_ext D.right
  · rcases le_total a D.b with h|h
    · exact cast_ext h hL hM
    · exact cast_down h hL
  rw [← D.front_high,hF,D.front_high]

lemma lift_fibre (D : Lane l) (a : ℕ) (Y : Finset ℕ) (Z : Finset (Word (D.b-a)))
    (h : ∀ y ∈ Y, y < 17*4^l)
    (he : ∀ x ∈ Y, ∀ y ∈ Y, (x:Word a) = (y:Word a) ∧ D.front x = D.front y)
    (hz : ∀ y ∈ Y, Splice.cut a D.b y ∈ Z) : Y.card ≤ Z.card*17 := by
  refine count_rows Y (Splice.cut a D.b) Z hz ?_
  intro z _
  let T := cell Y (Splice.cut a D.b) z
  rcases T.eq_empty_or_nonempty with ht|⟨x,hx⟩
  · change T.card ≤ _
    rw [ht,card_empty]
    exact Nat.zero_le _
  obtain ⟨hl,hu⟩ := mem_cell.mp hx
  refine residues T id (x:Word l) (fun _ _ _ _ h => h) (fun _ hy => h _ (mem_cell.mp hy).1) ?_
  intro y hy
  obtain ⟨hv,hr⟩ := mem_cell.mp hy
  obtain ⟨ha,hb⟩ := he y hv x hl
  exact unique_residue D a ha hb (hr.trans hu.symm)

lemma fibre_bound (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    {α : Tags j} {v : Word (lane l).width}
    (hy : ∀ y ∈ Y, y < 17*4^l ∧ (y:Word l) ∈ R.layer (fabric l) α)
    (hu : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hf : ∀ y ∈ Y, (lane l).front y = v) (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ 68*clash n l := by
  let a := (lane n).a
  let b := (lane l).b
  have he (x : ℕ) (hx : x ∈ Y) (y : ℕ) (hy' : y ∈ Y) :=
    And.intro ((hu _ hx).trans (hu _ hy').symm) ((hf _ hx).trans (hf _ hy').symm)
  have ht (y : ℕ) (hy' : y ∈ Y) := (hy _ hy').1
  rcases le_total a b with ha|ha
  · let Z := lakeSet n l u α.1 V.val (R.φ α).val
    have hz : ∀ y ∈ Y, Splice.cut a b y ∈ Z := fun y hy' =>
      lake_mem h (hy _ hy').2 (hv _ hy') (sum_val V y)
    apply (lift_fibre (lane l) a Y Z ht he hz).trans
    have hh := lake_size hn hl h ha u α.1 V.val (R.φ α).val
    change Z.card ≤ _ at hh
    omega
  · let Z : Finset (Word (b-a)) := {Splice.cut a b U.val}
    have hz : ∀ y ∈ Y, Splice.cut a b y ∈ Z := fun y hy' =>
      mem_singleton.mpr (prefix_cut ha (hu _ hy'))
    apply (lift_fibre (lane l) a Y Z ht he hz).trans
    rw [show Z.card = 1 from card_singleton _]
    have := clash_one n l
    omega


abbrev Slips (n k : ℕ) := Finset (Tags k × Word (lane n).width)

lemma ticket_bound (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    (T : Slips l j) (hy : ∀ y ∈ Y, y < 17*4^l ∧
      ∃ i, (y:Word l) ∈ R.layer (fabric l) i ∧ (i,(lane l).front y) ∈ T)
    (hu : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ T.card*(68*clash n l) := by
  let G (t : Tags j × Word (lane l).width) := Y.filter fun y : ℕ =>
    (y:Word l) ∈ R.layer (fabric l) t.1 ∧ (lane l).front y = t.2
  apply by_bound Y T _ G
  · intro y hy'
    obtain ⟨i,hi,ht⟩ := (hy _ hy').2
    exact ⟨(i,_),ht,mem_filter.mpr ⟨hy',hi,rfl⟩⟩
  intro t _
  apply fibre_bound (R := R) (α := t.1) (v := t.2) (U := U) (V := V) (u := u) hn hl h
  · exact fun _ h' => ⟨(hy _ (mem_filter.mp h').1).1,(mem_filter.mp h').2.1⟩
  · exact fun _ h' => hu _ (mem_filter.mp h').1
  · exact fun _ h' => (mem_filter.mp h').2.2
  exact fun _ h' => hv _ (mem_filter.mp h').1

end Erdos749.Jetty
