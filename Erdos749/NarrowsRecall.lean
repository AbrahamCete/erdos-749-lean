import Erdos749.NarrowsFlank

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)

def probeFar (R : Plate l) (b : ℕ) (u : Mark n) (V : Word n) (x : ℕ) :=
  univ.biUnion fun e : Fin 2 => tests (stamp R) b (gapBox l) {0} (trail l b u)
    (hand l x) (Splice.cut (edge l) b x) (Splice.cut b l V.val - (e.val:Word (l-b)))

lemma probeFar_size (hn : Mature n) (hr : Licensed R L) (hc : cove n ≤ b) (hb : b ≤ l)
    (he : Edge b) (hu : l ≤ edge n) (ha : edge l ≤ b)
    (u : Mark n) (V : Word n) (x : ℕ) :
    (probeFar R b u V x).card ≤ 8*L := by
  apply (card_biUnion_le_card_mul _ _ (4*L) ?_).trans
  · rw [card_univ,Fintype.card_fin];omega
  intro e _
  exact test_price ha hb (hr.strong _ (far_in hn hr.ready hc hb he hu ha u)
    (shapeFar_size hn hr.ready hc hb he hu ha u)) _ _ _

lemma probeFar_mem (hl : Mature l) (hb : b ≤ l) (hu : l ≤ n) (ha : edge l ≤ b)
    (hy : (y:Word l) ∈ launch R vₗ) (hx : Seen (chart n) uₙ (V-y).val)
    (he : (x:Word (lo l)) = (y:Word (lo l)))
    (hf : Splice.cut (edge l) b x = Splice.cut (edge l) b y) :
    (vₗ,face l y) ∈ probeFar R b uₙ V x := by
  obtain ⟨e,he',hh⟩ := cut_sum hu (sum_val V y) b
  refine mem_biUnion.mpr ⟨⟨e,he'⟩,mem_univ _,mem_filter.mpr ⟨ticket hl hy,?_,?_,?_⟩⟩
  · dsimp only
    rw [face_low,gapBox,tensor_mem hl.wing,bot_sub hl.low_mask,hand_lo hl,hand_lo hl,he,
      sub_self]
    exact ⟨mem_singleton_self _,mem_univ _⟩
  · dsimp only
    rw [face_mid hb,hf,sub_self]
    exact mem_singleton_self _
  dsimp only
  rw [face_end ha hb,← hh,add_sub_cancel_right,add_sub_cancel_right]
  exact trail_mem hx l b

lemma recall_far (hn : Mature n) (hr : Licensed R L)
    (hc : cove n ≤ b) (hb : b ≤ l) (he : Edge b) (hu : l ≤ edge n) (ha : edge l ≤ b)
    (hy : ∀ y ∈ Y, (y:Word l) ∈ launch R vₗ)
    (hv : ∀ y ∈ Y, Seen (chart n) uₙ (V-y).val)
    (hf : Fixed (lo l) Y) (hg : Same Y (Splice.cut (edge l) b)) :
    (Y.image (face l)).card ≤ 8*L := by
  rcases Y.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  apply le_trans _ (probeFar_size hn hr hc hb he hu ha uₙ V x)
  apply card_le_card_of_injOn (fun z => (vₗ,z))
  · intro _ h
    obtain ⟨y,hh,rfl⟩ := mem_image.mp h
    exact probeFar_mem hr.ready hb (hu.trans (edge_le _)) ha (hy _ hh) (hv _ hh)
      (hf x hx y hh) (hg x hx y hh)
  exact fun _ _ _ _ h => congrArg Prod.snd h

lemma recall_full (hn : Mature n) (hr : Licensed R L) (ha : cove n ≤ l) (hu : l ≤ edge n)
    (hy : ∀ y ∈ Y, (y:Word l) ∈ launch R vₗ)
    (hv : ∀ y ∈ Y, Seen (chart n) uₙ (V-y).val)
    (hf : Fixed (lo l) Y) (hg : cove n ≤ edge l ∨ Fixed (cove n) Y) :
    (Y.image (face l)).card ≤ 8*L := by
  rcases le_total (cove n) (edge l) with ht|ht
  · exact recall_far hn hr ht (edge_le l) (high_edge l) hu le_rfl hy hv hf
      (fun _ _ _ _ => cut_empty ..)
  apply recall_far hn hr le_rfl ha (edge_cove n) hu ht hy hv hf
  rcases hg with he|he
  · rw [le_antisymm he ht];exact fun _ _ _ _ => cut_empty ..
  exact fun _ hx _ hy' => prefix_cut le_rfl (he _ hx _ hy')

end Erdos749.Narrows
