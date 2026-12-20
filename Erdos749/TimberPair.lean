import Erdos749.TimberRibbons

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def clash (n l : ℕ) := choices (inside n) (book.tag n) (book.tag l)

lemma clash_one (n l : ℕ) : 1 ≤ clash n l := (choices_bounds ..).1
lemma clash_small (h : Mature n) (l : ℕ) : clash n l ≤ purse n :=
  (choices_bounds ..).2.trans (Nat.pow_le_pow_right (by decide) h.inside_size)
lemma clash_near (h : Mature n) (hl : l < n) (hd : n-l ≤ radius n) :
    clash n l = 1 := book.next _ h _ hl hd
lemma clash_rate (h : Mature n) (hl : l < n) :
    clash n l ^ 4 ≤ n-l := book.span _ h _ hl

lemma mixed_dye (h : Mature n) (g : Mature l) (u v : Bool)
    (hi : i ∈ inside n) (hj : i ∈ inside l) :
    Bound (dyed n u i) (dyed l v i) (if book.tag n i = book.tag l i then 2 else 1) := by
  split
  · intro z
    exact (mixed_mono (below ..) (below ..)).trans ((rack i).sidon.cap z)
  · rename_i he
    exact (rack i).sidon.cross (below ..) (below ..)
      ((rack i).apart _ _ _ _ (label_lt h hi) (label_lt g hj) (Or.inr he))

lemma overlap (h : Mature n) (g : Mature l) (u v : Bool)
    (ha : Edge a) (hb : Edge b) (hu : a ≤ b)
    (hi : poles a b ⊆ inside n) (hj : poles a b ⊆ inside l) :
    Bound (panel (dyed n u) a b) (panel (dyed l v) a b) (clash n l) := by
  intro z
  apply le_trans _ (choices_mono hi (book.tag n) (book.tag l))
  exact panel_cap _ _ _ ha hb hu (fun _ hw => mixed_dye h g u v (hi hw) (hj hw)) _

lemma fabric_cap (h : Mature n) (u v : Bool) : Bound (fabric n u) (fabric n v) (purse n) :=
  fun _ => (overlap h h u v (low_edge n) (high_edge n) (lane n).left
    (Subset.refl _) (Subset.refl _) _).trans (clash_small h _)

lemma fabric_opp (h : Mature n) : Bound (fabric n false) (fabric n true) 1 := by
  have hh : ∏ _i ∈ inside n, (1:ℕ) = 1 := prod_const_one
  rw [← hh]
  exact panel_cap _ _ (fun _ => 1) (low_edge n) (high_edge n) (lane n).left
    (fun i hi => (rack i).sidon.cross (below ..) (below ..)
      ((rack i).apart _ _ _ _ (label_lt h hi) (label_lt h hi) (Or.inl (by decide))))

end Erdos749.Timber
