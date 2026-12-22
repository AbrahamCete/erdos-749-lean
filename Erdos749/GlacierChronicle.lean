import Erdos749.GlacierCore

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Two-sided chronology. All hits before (respectively after) one hit
have *both* endpoints strictly earlier (respectively later). Veto these
boundary hits before the core is peeled.
-/

def locus (F : Finset ℕ) (d : ℕ) := F.filter fun x => x+d ∈ F

def before (F : Finset ℕ) (d x : ℕ) := (locus F d).filter (· < x)

def after (F : Finset ℕ) (d x : ℕ) := (locus F d).filter (x < ·)

def fringe (F : Finset ℕ) (a b : ℕ) : ListAt :=
  fun d => ((locus F d).filter fun x => (before F d x).card < a) ∪
    ((locus F d).filter fun x => (after F d x).card < b)

lemma fringe_size (F : Finset ℕ) (a b d : ℕ) : (fringe F a b d).card ≤ a+b := by
  let L := (locus F d).filter fun x => (before F d x).card < a
  let R := (locus F d).filter fun x => (after F d x).card < b
  refine (card_union_le L R).trans (Nat.add_le_add ?_ ?_)
  · by_cases h : L.Nonempty
    · obtain ⟨x,hx,hh⟩ := L.exists_max_image id h
      have hs : L ⊆ insert x (before F d x) := by
        intro y hy
        exact mem_insert.mpr ((hh y hy : y ≤ x).eq_or_lt.imp_right
          (fun hn => mem_filter.mpr ⟨(mem_filter.mp hy).1,hn⟩))
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
    · simp [not_nonempty_iff_eq_empty.mp h]
  · by_cases h : R.Nonempty
    · obtain ⟨x,hx,hh⟩ := R.exists_min_image id h
      have hs : R ⊆ insert x (after F d x) := by
        intro y hy
        exact mem_insert.mpr ((hh y hy : x ≤ y).eq_or_lt.imp Eq.symm
          (fun hn => mem_filter.mpr ⟨(mem_filter.mp hy).1,hn⟩))
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (mem_filter.mp hx).2)
    · simp [not_nonempty_iff_eq_empty.mp h]

def Flanked (F : Finset ℕ) (a b : ℕ) (P : Finset ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P, x < y →
    a ≤ (before F (y-x) x).card ∧ b ≤ (after F (y-x) x).card

lemma flanked {P : Finset ℕ} (h : P ⊆ F) (hr : FreeOf (banned (fringe F a b)) P) :
    Flanked F a b P := by
  intro x hx y hy he
  have hh : x ∈ locus F (y-x) := mem_filter.mpr ⟨h hx,by rw [Nat.add_sub_of_le he.le]; exact h hy⟩
  have hn : x ∉ fringe F a b (y-x) := by
    intro ht
    apply hr _ hx _ hy he.ne
    right
    rwa [min_eq_left he.le,show step x y = y-x by unfold step; omega]
  exact ⟨le_of_not_gt (fun hl => hn (mem_union.mpr (.inl (mem_filter.mpr ⟨hh,hl⟩)))),
    le_of_not_gt (fun hu => hn (mem_union.mpr (.inr (mem_filter.mpr ⟨hh,hu⟩))))⟩

end Erdos749.Glacier
