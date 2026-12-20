import Erdos749.DialRoots

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]

open Polynomial Erdos749.Packets.Lift

def letters (p M : ℕ) [Fact p.Prime] : Finset (Form p) :=
  (unitBox (M^2)).biUnion fun i => {C (i:ZMod p),C (i:ZMod p)*X}

def stamp (a b c d : Form p) := a*(c+d) + c*(a+b)

def stamps (p M : ℕ) [Fact p.Prime] :=
  let L := letters p M
  ((L ×ˢ L) ×ˢ (L ×ˢ L)).image fun k => stamp k.1.1 k.1.2 k.2.1 k.2.2

lemma letters_size (p M : ℕ) [Fact p.Prime] : (letters p M).card ≤ 2*M^2 := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 2 (fun _ _ => card_le_two)).trans
  rw [smul_eq_mul,box_size,mul_comm]

lemma stamps_size (h : Layout p M R T) : 4*(stamps p M).card+1 < p := by
  have hh : (stamps p M).card ≤ (2*M^2)^4 := by
    apply card_image_le.trans
    have := letters_size p M
    rw [card_product,card_product,show (2*M^2)^4 =
      (2*M^2*(2*M^2))*(2*M^2*(2*M^2)) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul this this) (Nat.mul_le_mul this this)
  have := h.expand (le_refl (M^8)) (by decide : 8 < 9)
  have hp := h.pos
  have hq : 0 < M^8 := by positivity
  apply lt_of_le_of_lt _ (h.ample (by decide : 9 < 48))
  rw [mul_pow,← pow_mul] at hh
  norm_num at hh
  omega

variable {a b c d : Form p}

lemma degree (ha : a ∈ letters p M) :
    a.natDegree ≤ 1 ∧ ∃ i ∈ unitBox (M^2), a.eval 1 = i := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp ha
  rcases mem_insert.mp hu with rfl|he
  · exact ⟨by simp,_,hi,by simp⟩
  rw [mem_singleton.mp he]
  exact ⟨natDegree_mul_le.trans (by simp),_,hi,by simp⟩

lemma worth (ha : a ∈ letters p M) (hb : b ∈ letters p M) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 2*M^2 ∧ (a+b).eval 1 = i := by
  obtain ⟨i,hi,hi'⟩ := (degree ha).2
  obtain ⟨j,hj,hj'⟩ := (degree hb).2
  simp only [unitBox,mem_Icc] at hi hj
  exact ⟨i+j,by omega,by omega,by rw [eval_add,hi',hj',Nat.cast_add]⟩

lemma worth_mul (ha : a ∈ letters p M) (hb : b ∈ letters p M) (hc : c ∈ letters p M) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 2*M^4 ∧ (a*(b+c)).eval 1 = i := by
  obtain ⟨i,hi,hi'⟩ := (degree ha).2
  obtain ⟨j,hj,hj',hj''⟩ := worth hb hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact ⟨i*j,Nat.mul_pos hl hj,(Nat.mul_le_mul hu hj').trans (le_of_eq (by ring)),
    by rw [eval_mul,hi',hj'',Nat.cast_mul]⟩

lemma clean (h : Layout p M R T) (hq : a ∈ stamps p M) :
    a.eval 1 ≠ 0 ∧ a.natDegree ≤ 2 := by
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hh,rfl⟩ := mem_image.mp hq
  simp only [mem_product] at hh
  rcases hh with ⟨⟨ha,hb⟩,hc,hd⟩
  change (stamp a b c d).eval 1 ≠ 0 ∧ (stamp a b c d).natDegree ≤ 2
  unfold stamp
  constructor
  · obtain ⟨i,hi,hi',hi''⟩ := worth_mul ha hc hd
    obtain ⟨j,hj,hj',hj''⟩ := worth_mul hc ha hb
    rw [eval_add,hi'',hj'',← Nat.cast_add]
    have hl := h.expand (le_refl (M^4)) (by decide : 4 < 5)
    have hu := h.ample (by decide : 5 < 48)
    exact mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (Nat.add_le_add (degree ha).1
      (natDegree_add_le_of_degree_le (degree hc).1 (degree hd).1))
  exact natDegree_mul_le.trans (Nat.add_le_add (degree hc).1
    (natDegree_add_le_of_degree_le (degree ha).1 (degree hb).1))

end Erdos749.Dial
