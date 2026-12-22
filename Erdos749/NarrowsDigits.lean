import Erdos749.NarrowsTone

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {E Y Z : Finset ℕ} {V : Word n}

def digit (i w y : ℕ) : Word w := ((y / 4^i : ℕ) : Word w)

lemma digit_top (x : Word n) : digit i w x.val = top i w x := rfl

lemma contained (h : a ≤ i) (h' : i+w ≤ b) (he : Splice.cut a b x = Splice.cut a b y) :
    digit i w x = digit i w y := by
  have hh := subcut h (Nat.le_add_right i w) h' he
  unfold Splice.cut at hh
  rw [Nat.add_sub_cancel_left] at hh
  exact hh

lemma digit_ext (hl : (x:Word i) = (y:Word i)) (hh : digit i w x = digit i w y) :
    (x:Word (i+w)) = (y:Word (i+w)) := by
  apply word_ext (u:=i) (v:=w) rfl
  · rw [bot_cast (by omega),bot_cast (by omega),hl]
  rw [top_cast le_rfl,top_cast le_rfl]
  exact hh

lemma fixed_lower (h : i ≤ n) (V : Word n) (he : (x:Word i) = (y:Word i)) :
    ((V-x).val:Word i) = ((V-y).val:Word i) := by
  change bot i (V-(x:Word n)) = bot i (V-(y:Word n))
  rw [bot_sub h,bot_sub h,bot_cast h,bot_cast h,he]

/-- At fixed lower residue the carry is determined, not a second choice. -/
lemma sum_digit (h : i+w ≤ n) (V : Word n) (y : ℕ) :
    digit i w y + digit i w (V-y).val =
      top i w V - (pass (y:Word i) (bot i V-y) : Word w) := by
  apply eq_sub_iff_add_eq.mpr
  have hh := top_sum h (y:Word n) (V-y)
  rw [add_sub_cancel,bot_sub (by omega),top_cast h,bot_cast (by omega)] at hh
  exact hh.symm

def Same {α : Type} (Y : Finset ℕ) (f : ℕ → α) := ∀ x ∈ Y, ∀ y ∈ Y, f x = f y
def Fixed (i : ℕ) (Y : Finset ℕ) := Same Y (fun y => (y:Word i))

lemma Same.mono {α : Type} {f : ℕ → α} (hy : Same Y f) (hz : Z ⊆ Y) : Same Z f :=
  fun _ hx _ hy' => hy _ (hz hx) _ (hz hy')

lemma Fixed.mono (hy : Fixed i Y) (hz : Z ⊆ Y) : Fixed i Z := Same.mono hy hz

lemma Fixed.crop (hy : Fixed i Y) (h : j ≤ i) : Fixed j Y :=
  fun _ hx _ hy' => cast_down h (hy _ hx _ hy')

lemma Fixed.one (hy : Fixed i Y) (he : Same Y (digit i w)) : Fixed (i+w) Y :=
  fun _ hx _ hy' => digit_ext (hy _ hx _ hy') (he _ hx _ hy')

lemma Fixed.swap (hy : Fixed i Y) (h : i ≤ n) (V : Word n) :
    Same Y (fun y => ((V-y).val:Word i)) :=
  fun _ hx _ hy' => fixed_lower h V (hy _ hx _ hy')

lemma Same.single {α : Type} [DecidableEq α] {f : ℕ → α} (hy : Same Y f) :
    (Y.image f).card ≤ 1 := by
  apply card_le_one.mpr
  intro _ hx _ hy'
  obtain ⟨x,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hb,rfl⟩ := mem_image.mp hy'
  exact hy x ha y hb

def Limit (t K : ℕ) (Y : Finset ℕ) :=
  ∀ Z ⊆ Y, Fixed t Z → Z.card ≤ K

lemma Limit.mono (hy : Limit t K Y) (hz : Z ⊆ Y) : Limit t K Z :=
  fun _ hs => hy _ (hs.trans hz)

lemma Limit.step (hh : Limit (i+w) K Y) (hi : Fixed i Y) :
    Y.card ≤ (Y.image (digit i w)).card*K := by
  apply count_rows Y (digit i w) _ (fun y hy => mem_image_of_mem _ hy)
  intro z _
  have hs : cell Y (digit i w) z ⊆ Y := fun _ h => (mem_cell.mp h).1
  apply hh _ hs
  exact (hi.mono hs).one fun _ hx _ hy => (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm

lemma residue_limit (t : ℕ) (Y : Finset ℕ) :
    ∃ Z ⊆ Y, Limit t 1 Z ∧ Z.card = (Y.image (fun y : ℕ => (y:Word t))).card := by
  let f (y : ℕ) := (y:Word t)
  let S := Y.image f
  have hr (z : Word t) : ∃ y : ℕ, z ∈ S → y ∈ Y ∧ f y = z := by
    by_cases hz : z ∈ S
    · obtain ⟨y,hy,hf⟩ := mem_image.mp hz
      exact ⟨y,fun _ => ⟨hy,hf⟩⟩
    exact ⟨0,fun h => False.elim (hz h)⟩
  choose g hg using hr
  refine ⟨S.image g,?_,?_,card_image_of_injOn ?_⟩
  · intro _ h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hg z hz).1
  · intro X hx he
    apply card_le_one.mpr
    intro x ha y hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hx ha)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hx hb)
    exact congrArg g ((hg _ hu).2.symm.trans ((he _ ha _ hb).trans (hg _ hv).2))
  intro x hx y hy he
  exact (hg x hx).2.symm.trans ((congrArg f he).trans (hg y hy).2)

end Erdos749.Narrows
