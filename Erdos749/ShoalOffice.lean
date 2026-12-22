import Erdos749.ShoalRoof

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n}

def spots (l : ℕ) := (Icc (lane l).b l).filter Edge

def agenda (l : ℕ) :=
  (range (l^2)).filter fun n => Mature n ∧ l ≤ n ∧ (lane n).a ≤ l

lemma scheduled (h : Mature n) (hl : l ≤ n) (ha : (lane n).a ≤ l) : n ∈ agenda l :=
  mem_filter.mpr ⟨mem_range.mpr (h.delay ha),h,hl,ha⟩

def trim (l b : ℕ) (u : Mark n) := panel (ribbon n u) (lane l).b b

def trail (l n b : ℕ) :=
  univ.biUnion fun i : Mark n => panel (ribbon n i) b l

def forms (l n b : ℕ) : Finset (Finset (Word (lane l).width)) :=
  insert (probe (lane l) b (trail l n b))
    (univ.biUnion fun i : Mark n =>
      {pinpoint (lane l) b (trim l b i), broad (lane l) b (trim l b i)})

def office (l : ℕ) := insert (peak (lane l))
  ((agenda l).biUnion fun n => (spots l).biUnion (forms l n))

lemma peak_in (l : ℕ) : peak (lane l) ∈ office l := mem_insert_self ..

lemma forms_in (ha : n ∈ agenda l) (hb : b ∈ spots l) : forms l n b ⊆ office l :=
  fun _ hw => mem_insert_of_mem (mem_biUnion.mpr ⟨_,ha,mem_biUnion.mpr ⟨_,hb,hw⟩⟩)

lemma pin_in (ha : n ∈ agenda l) (hb : b ∈ spots l) (i : Mark n) :
    pinpoint (lane l) b (trim l b i) ∈ office l :=
  forms_in ha hb (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩))

lemma broad_in (ha : n ∈ agenda l) (hb : b ∈ spots l) (i : Mark n) :
    broad (lane l) b (trim l b i) ∈ office l :=
  forms_in ha hb (mem_insert_of_mem (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩))

lemma probe_in (ha : n ∈ agenda l) (hb : b ∈ spots l) :
    probe (lane l) b (trail l n b) ∈ office l :=
  forms_in ha hb (mem_insert_self ..)

lemma marks (n : ℕ) : Fintype.card (Mark n) = 2*copies n := by simp [Mark,Tags]

lemma trim_size (h : Mature n) (hb : (lane l).b ≤ b) (he : Edge b) (i : Mark n) :
    (trim l b i).card ≤ 2^(b-(lane l).b) := segment h i (high_edge l) he hb

lemma trail_size (g : Mature l) (ha : n ∈ agenda l) (hu : b ≤ l) (he : Edge b) :
    (trail l n b).card ≤ 2^(l-b+(lane l).a/2) := by
  obtain ⟨h,hl,hb⟩ := (mem_filter.mp ha).2
  have hm : 2*copies n ≤ 2^(1+2*pitch l) := by
    rw [pow_add, pow_one, mul_comm 2 (pitch l), pow_mul]
    exact Nat.mul_le_mul_left _ ((copies_n h).trans ((h.reach hb hl).le.trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)))
  unfold trail
  apply (card_biUnion_le_card_mul _ _ _ (fun i _ => partial_size h i he hu)).trans
  rw [card_univ, marks]
  apply (Nat.mul_le_mul_right _ hm).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [g.low]; have := pitch_pos l; omega)

lemma probe_bound (g : Mature l) (ha : n ∈ agenda l) (hb : b ∈ spots l) :
    (probe (lane l) b (trail l n b)).card ≤ 2^((lane l).width-(lane l).a/2) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hb).1
  exact probe_size hl hu (trail_size g ha hu (mem_filter.mp hb).2)

lemma local_sizes {B : ℝ} (g : Mature l) (hd : Scale (lane l) k B)
    {W : Finset (Word (lane l).width)} (hw : W ∈ office l) :
    W.card ≤ 2^((lane l).width+(lane l).bump) := by
  rcases mem_insert.mp hw with rfl|hs
  · exact (peak_size hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨n,ha,hs⟩ := mem_biUnion.mp hs
  obtain ⟨b,hb,hw⟩ := mem_biUnion.mp hs
  rcases mem_insert.mp hw with rfl|hw
  · exact (probe_bound g ha hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,_,hw⟩ := mem_biUnion.mp hw
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hb).1
  have ht := trim_size (mem_filter.mp ha).2.1 hl (mem_filter.mp hb).2 i
  rcases mem_insert.mp hw with rfl|hw
  · exact (point_size hl hu ht).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain rfl := mem_singleton.mp hw
  exact broad_size hl hu ht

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
  have ha (n : ℕ) (hn : n ∈ agenda l) (b : ℕ) : (forms l n b).card ≤ 5*E^2 := by
    have hc := (copies_n (mem_filter.mp hn).2.1).trans
      ((mem_range.mp (mem_filter.mp hn).1).le.trans (Nat.pow_le_pow_left he.le _))
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ (card_biUnion_le_card_mul _ _ 2 (fun _ _ => card_le_two)) |>.trans
    rw [card_univ, marks]
    have : 0 < E^2 := pow_pos (show 0 < E by omega) _
    omega
  unfold office
  apply (card_insert_le ..).trans
  apply (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ (E*(5*E^2))
    (fun n hn => (card_biUnion_le_card_mul _ _ _ (fun b _ => ha n hn b)).trans
      (Nat.mul_le_mul_right _ hs)))).trans
  apply (Nat.succ_le_succ (Nat.mul_le_mul_right _ ht)).trans
  rw [pow_add,mul_comm 5 (epoch l+1),pow_mul]
  change E^2 * (E * (5*E^2)) + 1 ≤ 8*E^5
  rw [show E^2 * (E * (5*E^2)) = 5*E^5 by ring]
  have : 0 < E^5 := pow_pos (show 0 < E by omega) _
  omega

structure Licensed (P : Plate n) (L : ℕ) : Prop where
  ready : Mature n
  regular : Regular (stamp P) (office n) L
  strong : ∀ W ∈ office n, W.card ≤ 2^((lane n).width-(lane n).a/2) →
    ∀ t, ((stamp P).query W t).card ≤ L

lemma Licensed.few (h : Licensed P L) : copies n ≤ purse n^3 := copies_few h.ready
lemma Licensed.many (_h : Licensed P L) : 0 < copies n := copies_pos n

def Sealed (P : Plate n) (L : ℕ) := P = nap n ∨ Start n ∧ Licensed P L

lemma Sealed.opened (h : Sealed P L) {x : Word n} (hx : x ∈ store P) : Licensed P L := by
  rcases h with he|hl
  · rw [he,nap_empty] at hx
    exact (notMem_empty _ hx).elim
  exact hl.2

end Erdos749.Shoal
