import Erdos749.KeelOffice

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

lemma strip (hn : (lane n).a ≤ a) (ha : Edge a) (hb : b ≤ (lane n).b)
    (hx : (lane n).body x ∈ sheet n iₙ) :
    Splice.cut a b x ∈ panel (ribbon n iₙ) a b :=
  portion (low_edge n) ha hn hb (fun _ _ => Subset.refl _) hx

def lakeSet (n l : ℕ) (u : Mark n) (v : Mark l) (z : ℕ) :=
  let a := (lane n).a
  let b := (lane l).b
  (univ : Finset (Fin 2)).biUnion fun i =>
    Trellis.meet (panel (ribbon l v) a b) (panel (ribbon n u) a b)
      (Splice.cut a b z - (i.val:Word (b-a)))

lemma lake_size (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    (hu : (lane n).a ≤ (lane l).b) (u : Mark n) (v : Mark l) (z : ℕ) :
    (lakeSet n l u v z).card ≤ 4*clash n l := by
  have hg := sheet_cap hn hl u v (low_edge n) (high_edge l) hu
    (interior le_rfl (high_mono h)) (interior (low_mono h) le_rfl)
  unfold lakeSet
  dsimp only
  apply (card_biUnion_le_card_mul _ _ (clash n l) ?_).trans
  · rw [card_univ, Fintype.card_fin]; omega
  · intro i _
    exact (mixed_symm _ _ _).le.trans (hg _)

lemma lake_mem (h : l ≤ n)
    {i : Mark l} (hy : (y:Word l) ∈ launch R i)
    (hx : (lane n).body x ∈ sheet n iₙ) (hz : (x:Word n)+y=z) :
    Splice.cut (lane n).a (lane l).b y ∈ lakeSet n l iₙ i z := by
  let a := (lane n).a
  have h₁ := strip le_rfl (low_edge n) (high_mono h) hx
  obtain ⟨e,he,h₂⟩ := cut_sum ((lane l).right.trans h) hz a
  have hf := strip (low_mono h) (low_edge n) le_rfl (middle hy)
  refine mem_biUnion.mpr ⟨⟨e,he⟩,mem_univ _,?_⟩
  apply meet_plus hf h₁
  rw [← h₂]
  dsimp only [a]
  abel

def agrees (u : Mark n) (V : Word n) (y : ℕ) :=
  (lane n).body (V-y).val ∈ sheet n u

lemma agrees_of {α : Mark n} (h : V-y ∈ launch P α) : agrees α V y :=
  ((lane n).mem_deck.mp h).2

lemma fibre_bound (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    {α : Mark l} {v : Word (lane l).width}
    (hy : ∀ y ∈ Y, y < 17*4^l ∧ (y:Word l) ∈ launch R α)
    (hu : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hf : ∀ y ∈ Y, (lane l).front y = v) (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ 68*clash n l := by
  let a := (lane n).a
  let b := (lane l).b
  have he (x : ℕ) (hx : x ∈ Y) (y : ℕ) (hy' : y ∈ Y) :=
    And.intro ((hu _ hx).trans (hu _ hy').symm) ((hf _ hx).trans (hf _ hy').symm)
  have ht (y : ℕ) (hy' : y ∈ Y) := (hy _ hy').1
  rcases le_total a b with ha|ha
  · let Z := lakeSet n l iₙ α V.val
    have hz : ∀ y ∈ Y, Splice.cut a b y ∈ Z := fun y hy' =>
      lake_mem h (hy _ hy').2 (hv _ hy') (sum_val V y)
    apply (lift_fibre (lane l) a Y Z ht he hz).trans
    have hh := lake_size hn hl h ha iₙ α V.val
    change Z.card ≤ _ at hh
    omega
  · let Z : Finset (Word (b-a)) := {Splice.cut a b U.val}
    have hz : ∀ y ∈ Y, Splice.cut a b y ∈ Z := fun y hy' =>
      mem_singleton.mpr (prefix_cut ha (hu _ hy'))
    apply (lift_fibre (lane l) a Y Z ht he hz).trans
    rw [show Z.card = 1 from card_singleton _]
    have := clash_one n l
    omega


abbrev Slips (n : ℕ) := Finset (Mark n × Word (lane n).width)

lemma ticket_bound (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    (T : Slips l) (hy : ∀ y ∈ Y, y < 17*4^l ∧
      ∃ i, (y:Word l) ∈ launch R i ∧ (i,(lane l).front y) ∈ T)
    (hu : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ T.card*(68*clash n l) := by
  let G (t : Mark l × Word (lane l).width) := Y.filter fun y : ℕ =>
    (y:Word l) ∈ launch R t.1 ∧ (lane l).front y = t.2
  apply by_bound Y T _ G
  · intro y hy'
    obtain ⟨i,hi,ht⟩ := (hy _ hy').2
    exact ⟨(i,_),ht,mem_filter.mpr ⟨hy',hi,rfl⟩⟩
  intro t _
  apply fibre_bound (R := R) (α := t.1) (v := t.2) (U := U) (V := V) (iₙ := iₙ) hn hl h
  · exact fun _ h' => ⟨(hy _ (mem_filter.mp h').1).1,(mem_filter.mp h').2.1⟩
  · exact fun _ h' => hu _ (mem_filter.mp h').1
  · exact fun _ h' => (mem_filter.mp h').2.2
  exact fun _ h' => hv _ (mem_filter.mp h').1

end Erdos749.Keel
