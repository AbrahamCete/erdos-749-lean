import Erdos749.TimberOffice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}

lemma dyed_trim (hn : (lane n).a ≤ a) (ha : Edge a) (hb : b ≤ (lane n).b)
    (hx : (lane n).body x ∈ fabric n u) :
    Splice.cut a b x ∈ panel (dyed n u) a b :=
  portion (low_edge n) ha hn hb (fun _ _ => Subset.refl _) hx

lemma white_trim (hn : (lane n).a ≤ a) (ha : Edge a) (hb : b ≤ (lane n).b)
    (hx : (lane n).body x ∈ fabric n u) :
    Splice.cut a b x ∈ panel white a b :=
  portion (low_edge n) ha hn hb (fun _ _ => below ..) hx

def lakeSet (n l : ℕ) (u v : Bool) (z p : ℕ) :=
  let a := (lane n).a
  let b := (lane l).b
  (univ : Finset Ports).biUnion fun i =>
    Harbor.slide (Trellis.meet (panel (dyed l v) a b) (panel (dyed n u) a b)
      (Splice.cut a b z - (i.1.val:Word (b-a)) - Splice.cut a b p - (i.2.val:Word (b-a))))
      (Splice.cut a b p + (i.2.val:Word (b-a)))

lemma lake_size (hn : Mature n) (hl : Mature l) (h : l ≤ n)
    (hu : (lane n).a ≤ (lane l).b) (u v : Bool) (z p : ℕ) :
    (lakeSet n l u v z p).card ≤ 4*clash n l := by
  have hg := overlap hn hl u v (low_edge n) (high_edge l) hu
    (interior le_rfl (high_mono h)) (interior (low_mono h) le_rfl)
  unfold lakeSet
  dsimp only
  apply (card_biUnion_le ..).trans
  apply le_trans (b := ∑ _i : Ports, clash n l)
  · apply sum_le_sum
    intro i _
    rw [slide_card]
    exact (mixed_symm _ _ _).le.trans (hg _)
  · rw [sum_const,card_univ,port_card,smul_eq_mul]

lemma lake_mem (h : l ≤ n)
    {i : Tags j} (hy : (y:Word l) ∈ R.layer (fabric l) i)
    (hx : (lane n).body x ∈ fabric n u) (hz : (x:Word n)+y=z) :
    Splice.cut (lane n).a (lane l).b y ∈ lakeSet n l u i.1 z (R.φ i).val := by
  let a := (lane n).a
  let b := (lane l).b
  have h₁ := dyed_trim le_rfl (low_edge n) (high_mono h) hx
  obtain ⟨e,he,h₂⟩ := cut_sum ((lane l).right.trans h) hz a
  obtain ⟨f,hf⟩ := R.piece (fabric l) hy le_rfl
    (fun _ hw => dyed_trim (low_mono h) (low_edge n) le_rfl hw)
  refine mem_biUnion.mpr ⟨(⟨e,he⟩,f),mem_univ _,?_⟩
  rw [mem_slide]
  dsimp only
  rw [sub_add_eq_sub_sub]
  apply meet_plus hf h₁
  rw [← h₂]
  dsimp only [a,b]
  abel

end Erdos749.Jetty
