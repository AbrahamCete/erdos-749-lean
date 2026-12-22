import Erdos749.EstuarySlice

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

variable {P : Plate n} {F : Fleet} {A : Set ℕ} {b₀ : ℝ}

def split (z : Word n) : Face n × Bodies n :=
  (face n z.val,Splice.cut (lo n) (place n) z.val,Splice.cut (tip n) (Narrows.edge n) z.val)

lemma split_inj (hn : Mature n) : Function.Injective (split (n:=n)) := by
  refine ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩).injective
  · rintro ⟨x,a,b⟩
    exact ⟨stitch n x a b,by rw [split,stitch_face hn,stitch_first hn,stitch_second hn]⟩
  rw [Fintype.card_prod,bodies_card,word_card,word_card,mul_comm,← pow_add,space_front hn]

lemma front_size (h : Result A F C L b₀ P) (u : Mark n) :
    (P u).card ≤ C*2^(desk n).width := by
  refine (Fjord.deck_of ?_ (h.calm u)).size
  obtain ⟨S,he,hc⟩ := h.raw
  rw [he]
  intro z
  obtain ⟨x,hx,y,hy,hu⟩ := hc u u z
  exact ⟨x,Page.flex_zero _ (Page.flex_zero _ hx),
    y,Page.flex_zero _ (Page.flex_zero _ hy),hu⟩

lemma layer_size (hn : Mature n) (h : Result A F C L b₀ P) (c : Bool) (i : Wire n) :
    (launch P (spare n c i)).card ≤ C*2^(desk n).width*(stock n c).card := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (front_size h (spare n c i)))
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : Word n =>
    ((split z).1,readout (Narrows.chart n) (split z).2 - phase n c i))
  · intro z hz
    obtain ⟨hu,hv⟩ := launch_mem.mp hz
    exact mem_product.mpr ⟨hu,(valid hn (X:=(split z).2) rfl rfl).mp hv⟩
  intro z _ y _ he
  apply split_inj hn
  refine Prod.ext ?_ ?_
  · have hh := congrArg Prod.fst he
    exact hh
  exact read_inj hn (Narrows.chart n) (sub_left_inj.mp (congrArg Prod.snd he))

lemma side_size (hn : Mature n) (h : Result A F C L b₀ P) (c : Bool) (k : ℕ) :
    ((selected k n).biUnion fun i => launch P (spare n c i)).card ≤ 8*k*C*2^n := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun i _ =>
    layer_size hn h c i)).trans ?_)
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (selected_size k n)).trans_eq ?_
  calc
    _ = 8*k*C*(quota n * (stock n c).card * 2^(desk n).width) := by ring
    _ = 8*k*C*2^n := by rw [stock_eq hn,← pow_add,space_front hn]

/-- At the source every circuit prefix costs only its *linear*
amplitude. The quota cancels independently of the size of the mask. -/
theorem slice_size (hn : Mature n) (h : Result A F C L b₀ P) (k : ℕ) :
    (slice k P).card ≤ 16*k*C*2^n := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun c _ =>
    side_size hn h c k)).trans ?_)
  rw [smul_eq_mul,card_univ,Fintype.card_bool]
  exact le_of_eq (by ring)

end Erdos749.Estuary
