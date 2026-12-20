import Erdos749.KeelWin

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

def near (F : Fleet) (P : Plate n) (z : Word n) :=
  ((Ico ((lane n).b+1) n).biUnion fun l => shell (state F l)).filter
    (fun y : ℕ => z-y ∈ store P)

lemma near_size (hF : earlier L F n) (P : Plate n) (z : Word n) :
    (near F P z).card ≤ (traffic F P (center n) z).card +
      (∑ j ∈ hops n, (traffic F P (middleZone n j) z).card) +
      (∑ s ∈ slots n, (traffic F P (outer n s) z).card) := by
  let E (s : ℕ) := traffic F P (outer n s) z
  let T (j : ℕ) := traffic F P (middleZone n j) z
  apply le_trans _ (Nat.add_le_add
    (Nat.add_le_add_left (card_biUnion_le (s:=hops n) (t:=T)) _)
    (card_biUnion_le (s:=slots n) (t:=E)))
  apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  obtain ⟨l,hl,hr⟩ := mem_biUnion.mp hy
  obtain ⟨hb,hl⟩ := mem_Ico.mp hl
  have hit (W : Zone) (hw : l ∈ W.members) : y ∈ traffic F P W z :=
    mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨l,hw,hr⟩,hz⟩
  rcases le_or_gt (n-l) (radius n) with hi|hi
  · exact mem_union_left _ (mem_union_left _ (hit (center n) (index_mem.mpr ⟨⟨hb,hl⟩,by omega,hi⟩)))
  rcases le_or_gt (n-l) (gate n) with hg|hg
  · obtain ⟨j,hj,h1,h2⟩ := Jetty.step_exists hi hg
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit (middleZone n j)
      (index_mem.mpr ⟨⟨hb,hl⟩,h1,h2⟩)⟩))
  · have hm := ((hF l hl).opened (mem_shell.mp hr).2).ready
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨slot l,in_slots (l:=l) (n:=n) ⟨hb,hl⟩,hit (outer n (slot l))
        (mem_filter.mpr ⟨mem_range.mpr hl,hb,hg,rfl,hm⟩)⟩)

lemma mixed_cost (F : Fleet) (P : Plate n) (z : Word n) :
    mixed (store P) (history (state F) n) z ≤
      (far F P z).card + (near F P z).card := by
  apply le_trans _ (card_union_le _ _)
  let H := far F P z ∪ near F P z
  apply le_trans _ (card_image_le (s:=H) (f:=fun y => z-(y:Word n)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hy⟩ := mem_meet.mp hx
  obtain ⟨y,hy,he⟩ := mem_history.mp hy
  have hh : z - (y:Word n) = x := by rw [he,sub_sub_cancel]
  have hw : z - (y:Word n) ∈ store P := hh.symm ▸ hx
  refine mem_image.mpr ⟨y,?_,hh⟩
  obtain ⟨l,hl,hr⟩ := mem_before.mp hy
  rcases le_or_gt l (lane n).b with hb|hb
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_before.mpr ⟨l,by omega,hr⟩,hw⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨l,mem_Ico.mpr ⟨hb,hl⟩,hr⟩,hw⟩)

lemma near_congr {F G : Fleet} (h : ∀ l < n, F l = G l) (P : Plate n) (z : Word n) :
    near F P z = near G P z := by
  have he : (Ico ((lane n).b+1) n).biUnion (fun l => shell (state F l)) =
      (Ico ((lane n).b+1) n).biUnion (fun l => shell (state G l)) := by
    apply biUnion_congr rfl
    intro l hl
    unfold state
    rw [h l (mem_Ico.mp hl).2]
  unfold near
  rw [he]

end Erdos749.Keel
