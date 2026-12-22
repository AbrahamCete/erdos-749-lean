import Erdos749.NarrowsForms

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

variable {P : Plate n}

def spots (l : ℕ) := (Icc (edge l) l).filter Edge

def agenda (l : ℕ) :=
  (range (l^2)).filter fun n => Mature n ∧ l ≤ n ∧ lo n ≤ l

lemma scheduled (h : Mature n) (hl : l ≤ n) (ha : lo n ≤ l) : n ∈ agenda l :=
  mem_filter.mpr ⟨mem_range.mpr (h.delay (by rw [h.low];exact ha)),h,hl,ha⟩

lemma future (h : Near l n) (hn : Mature n) : n ∈ agenda l :=
  scheduled hn h.2.le (hn.low_mask.trans (hn.field.trans (hn.cove_edge.trans h.1)))

def forms (l n b : ℕ) : Finset (Finset (Face l)) :=
  univ.biUnion fun i : Mark n => {shapeFar l b i,shapePin l b i,shapeMass l b i}

def office (l : ℕ) := insert (peak (desk l))
  (((agenda l).biUnion fun n => (spots l).biUnion (forms l n)).filter fun W =>
    W.card ≤ 2^((desk l).width+(desk l).bump))

lemma peak_in (l : ℕ) : peak (desk l) ∈ office l := mem_insert_self ..

lemma forms_in (ha : n ∈ agenda l) (hb : b ∈ spots l) {W : Finset (Face l)}
    (hw : W ∈ forms l n b) (hs : W.card ≤ 2^((desk l).width+(desk l).bump)) :
    W ∈ office l := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨_,ha,mem_biUnion.mpr ⟨_,hb,hw⟩⟩,hs⟩)

lemma pin_in (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (u : Mark n) :
    shapePin l b u ∈ office l :=
  forms_in (future h hn) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hu.trans h.1⟩,he⟩)
    (mem_biUnion.mpr ⟨u,mem_univ _,mem_insert_of_mem (mem_insert_self ..)⟩)
    ((shapePin_size hn hl h hb hu he u).trans (Nat.pow_le_pow_right (by decide) (by omega)))

lemma mass_in (hn : Mature n) (hl : Mature l) (h : Near l n)
    (hb : edge l ≤ b) (hu : b ≤ edge n) (he : Edge b) (u : Mark n) :
    shapeMass l b u ∈ office l :=
  forms_in (future h hn) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hu.trans h.1⟩,he⟩)
    (mem_biUnion.mpr ⟨u,mem_univ _,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)
    (shapeMass_size hn hl h hb hu he u)

lemma far_in (hn : Mature n) (hl : Mature l) (hc : cove n ≤ b) (hb : b ≤ l)
    (he : Edge b) (hu : l ≤ edge n) (ha : edge l ≤ b) (u : Mark n) :
    shapeFar l b u ∈ office l :=
  forms_in (scheduled hn (hu.trans (edge_le _)) (hn.low_mask.trans (hn.field.trans (hc.trans hb))))
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hb⟩,he⟩)
    (mem_biUnion.mpr ⟨u,mem_univ _,mem_insert_self ..⟩)
    ((shapeFar_size hn hl hc hb he hu ha u).trans (Nat.pow_le_pow_right (by decide) (by omega)))

lemma local_sizes {B : ℝ} (hd : Scale (desk l) k B)
    {W : Finset (Face l)} (hw : W ∈ office l) :
    W.card ≤ 2^((desk l).width+(desk l).bump) := by
  rcases mem_insert.mp hw with rfl|hs
  · exact (peak_size hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (mem_filter.mp hs).2

lemma local_number (l : ℕ) : (office l).card ≤ 2^(3+5*(epoch l+1)) := by
  let E := 2^(epoch l+1)
  have he : l < E := epoch_gt _
  have hs : (spots l).card ≤ E := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have ht : (agenda l).card ≤ E^2 := by
    apply (card_filter_le _ _).trans
    rw [card_range]
    exact Nat.pow_le_pow_left he.le _
  have ha (n : ℕ) (hn : n ∈ agenda l) (b : ℕ) : (forms l n b).card ≤ 7*E^2 := by
    have hc := (copies_n (mem_filter.mp hn).2.1).trans
      ((mem_range.mp (mem_filter.mp hn).1).le.trans (Nat.pow_le_pow_left he.le _))
    apply (card_biUnion_le_card_mul _ _ 3 (fun _ _ => (card_insert_le ..).trans (Nat.succ_le_succ card_le_two))).trans
    rw [card_univ, marks]
    have : 0 < E^2 := pow_pos (show 0 < E by omega) _
    omega
  unfold office
  apply (card_insert_le ..).trans
  apply (Nat.succ_le_succ (card_filter_le _ _)).trans
  apply (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ (E*(7*E^2))
    (fun n hn => (card_biUnion_le_card_mul _ _ _ (fun b _ => ha n hn b)).trans
      (Nat.mul_le_mul_right _ hs)))).trans
  apply (Nat.succ_le_succ (Nat.mul_le_mul_right _ ht)).trans
  rw [pow_add,mul_comm 5 (epoch l+1),pow_mul]
  change E^2 * (E * (7*E^2)) + 1 ≤ 8*E^5
  rw [show E^2 * (E * (7*E^2)) = 7*E^5 by ring]
  have : 0 < E^5 := pow_pos (show 0 < E by omega) _
  omega

structure Licensed (P : Plate n) (L : ℕ) : Prop where
  ready : Mature n
  regular : Regular (stamp P) (office n) L
  strong : ∀ W ∈ office n, W.card ≤ 2^((desk n).width-(desk n).a/2) →
    ∀ t, ((stamp P).query W t).card ≤ L

lemma Licensed.few (h : Licensed P L) : copies n ≤ purse n^3 := copies_few h.ready
lemma Licensed.many (_h : Licensed P L) : 0 < copies n := copies_pos n

def Sealed (P : Plate n) (L : ℕ) := P = nap n ∨ Start n ∧ Licensed P L

lemma Sealed.opened (h : Sealed P L) {x : Word n} (hx : x ∈ store P) : Licensed P L := by
  rcases h with he|hl
  · rw [he,nap_empty] at hx
    exact (notMem_empty _ hx).elim
  exact hl.2

end Erdos749.Narrows
