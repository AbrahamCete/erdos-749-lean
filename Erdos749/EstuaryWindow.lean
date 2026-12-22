import Erdos749.NarrowsSlot
import Erdos749.EstuaryPair

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {S T : Finset (Word w)}

lemma narrow_top (h : Shoal.Aperture S) (hw : w/2+w/2=w) :
  ∃ B ⊆ S, S.card ≤ B.card*4 ∧ Set.InjOn (top (m:=w) (w/2) (w/2)) B := by
  let f := top (w/2) (w/2) (m:=w)
  let X := S.image f
  have hc : S.card ≤ X.card*4 :=
    count_rows S f X (fun x hx => mem_image_of_mem _ hx) (fun z _ => h.high _ hw z)
  have hg (x : ↥X) : ∃ y ∈ S, f y = x.val := mem_image.mp x.property
  choose g hS he using hg
  refine ⟨univ.image g,?_,?_,?_⟩
  · exact image_subset_iff.mpr (fun x _ => hS x)
  · have hin : Function.Injective g := fun x y h => Subtype.ext
      ((he x).symm.trans ((congrArg f h).trans (he y)))
    rwa [card_image_of_injective _ hin,card_univ,Fintype.card_coe]
  intro a ha b hb he'
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  exact congrArg g (Subtype.ext ((he x).symm.trans (he'.trans (he y))))

lemma translate_open (h : Shoal.Aperture S) (ht : T ⊆ S)
    (hi : Set.InjOn (top (m:=w) (w/2) (w/2)) T) (e : Word w) :
    Shoal.Aperture (Harbor.slide T e) := by
  constructor
  · intro j hj z
    apply le_trans _ (h.low j hj (z-bot j e))
    apply card_le_card_of_injOn (· - e)
    · intro x hx
      obtain ⟨hu,he⟩ := mem_cell.mp hx
      exact mem_cell.mpr ⟨ht (Harbor.mem_slide.mp hu),by rw [bot_sub (by omega),he]⟩
    exact fun _ _ _ _ he => sub_left_inj.mp he
  intro j hj z
  let F (x : Word w) := top j j (x-e)
  let Y := cell (Harbor.slide T e) (top j j) z
  have hh (t) : (cell Y F t).card ≤ 2 := by
    refine le_trans (card_le_one.mpr ?_) (by decide)
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_cell.mp hx
    obtain ⟨hy,hf⟩ := mem_cell.mp hy
    rw [show w/2 = j by omega] at hi
    apply sub_left_inj.mp (hi (Harbor.mem_slide.mp (mem_cell.mp hx).1)
      (Harbor.mem_slide.mp (mem_cell.mp hy).1) (he.trans hf.symm))
  let Z := (range 2).image fun t : ℕ => z-top j j e-(t:Word j)
  have hc : Z.card ≤ 2 := card_image_le.trans (card_range _).le
  apply le_trans _ (Nat.mul_le_mul_right 2 hc)
  apply count_rows Y F Z _ (fun t _ => hh t)
  intro x hx
  have he := top_sum hj.le (x-e) e
  rw [sub_add_cancel,(mem_cell.mp hx).2] at he
  exact mem_image.mpr ⟨_,mem_range.mpr (pass_lt _ _),by unfold F;rw [he];abel⟩

end Erdos749.Estuary
