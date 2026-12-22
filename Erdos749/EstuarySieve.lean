import Erdos749.EstuaryWindow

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

open Shoal (feeBits cost Aperture)
set_option exponentiation.threshold 2048

def tax : ℕ := 2^17
def worth (w : ℕ) := 2^(w-tax)

lemma tax_floor (hn : Mature n) (i : ℕ) : tax ≤ grain n i :=
  (by decide : tax ≤ 2^128).trans (thick hn i)

lemma worth_eq (hw : tax ≤ w) : 2^tax * worth w = 2^w := by
  rw [worth,← pow_add,Nat.add_sub_of_le hw]

lemma large_page (hn : Mature n) (hw : basePitch n ≤ w) :
    ∃ S ∈ guide n w, 2^w ≤ 2^feeBits * S.card := by
  let Z := (guide n w).biUnion id
  have hh : univ ⊆ Z + Z := by
    intro z _
    unfold Z
    rw [guide_eq hn hw]
    obtain ⟨S,hS,T,hT,x,hx,y,hy,he⟩ := (shelf w (opened hn hw)).basis (tone n) z
    exact Finset.mem_add.mpr ⟨x,mem_biUnion.mpr ⟨S,hS,hx⟩,y,mem_biUnion.mpr ⟨T,hT,hy⟩,he⟩
  have hu : 2^w ≤ Z.card := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [← mul_pow,show 2*2=4 by rfl,←word_card,←card_univ]
    exact (card_le_card hh).trans card_add_le
  obtain ⟨S,hS,he⟩ := exists_max_image (guide n w) card (guide_exists ..)
  have hc : (guide n w).card ≤ 2^feeBits := by
    rw [guide_eq hn hw]
    exact ((shelf w (opened hn hw)).ways _).trans cost
  refine ⟨S,hS,hu.trans (card_biUnion_le.trans ?_)⟩
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  simpa only [smul_eq_mul,id_eq] using sum_le_card_nsmul (guide n w) card S.card he

structure Pair (n w : ℕ) where
  entry : Bool → Finset (Word w)
  size : ∀ c, (entry c).card = worth w
  listed : ∃ S ∈ guide n w, ∀ c, entry c ⊆ S
  open_shift : ∀ c e, Aperture (Harbor.slide (entry c) e)
  apart : Disjoint (entry false) (entry true)

lemma harvest (hn : Mature n) (i : ℕ) : Nonempty (Pair n (grain n i)) := by
  let w := grain n i
  obtain ⟨S,hS,hc⟩ := large_page hn (grain_lb n i)
  have ha : Aperture S := by
    have hh := hS
    rw [guide_eq hn (grain_lb n i)] at hh
    exact (shelf _ (opened hn (grain_lb _ _))).aperture _ _ hh
  obtain ⟨U,hU,hu,hi⟩ := narrow_top ha (half_eq hn i)
  have h8 : 8 * worth w ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^feeBits)
    rw [← mul_assoc,show 8=2^3 by rfl,← pow_add]
    refine le_trans ?_ hc
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by decide : feeBits + 3 ≤ tax))).trans (worth_eq (tax_floor hn i)).le
  have h2 : 2*worth w ≤ U.card := by omega
  obtain ⟨A,hA,hca⟩ := exists_subset_card_eq (show worth w ≤ U.card by omega)
  obtain ⟨B,hB,hcb⟩ := exists_subset_card_eq (show worth w ≤ (U \ A).card by
    rw [card_sdiff_of_subset hA];omega)
  have hb : B ⊆ U := hB.trans sdiff_subset
  let f := fun b : Bool => if b then B else A
  have hf (b : Bool) : f b ⊆ U := by cases b; exact hA;exact hb
  refine ⟨⟨f,?_,⟨S,hS,fun c => (hf c).trans hU⟩,
    fun c => translate_open ha ((hf c).trans hU) (hi.mono (hf c)),?_⟩⟩
  · intro c;cases c; exact hca;exact hcb
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hB hy)).2 hx

end Erdos749.Estuary
